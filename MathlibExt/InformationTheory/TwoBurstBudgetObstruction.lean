/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Rectangular obstructions for two burst inventories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan describes worst-case corruptions and relative Hamming
distance. The two-width coverage certificate is local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.TwoBurstBudgetObstruction
open Finset

/-- **Two inventories of burst repairs on an integer line.**
Each short repair started at $x$ covers the integer positions from $x$ through $x+a$;
a long repair covers $x$ through $x+b$. All marked positions must be covered, using
at most $A$ short starts and $B$ long starts. Repairs may overlap and need not start
at a marked position. Repeating the same start for the same width never helps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan describes worst-case corrupted positions. The two burst
inventories used here are local. -/
def fits (a b A B : ℕ) (S : Finset ℕ) := ∃ U V : Finset ℕ, U.card≤A ∧ V.card≤B ∧
  ∀ s∈S, (∃ u∈U,u≤s ∧ s≤u+a) ∨ (∃ v∈V,v≤s ∧ s≤v+b)

private theorem mono {a b i j I J} {S T : Finset ℕ} (h : fits a b i j S)
    (sub : T ⊆ S) (l : i ≤ I) (r : j ≤ J) : fits a b I J T := by
  obtain ⟨U,V,uc,vc,cover⟩ := h; exact ⟨U,V,uc.trans l,vc.trans r,fun s hs ↦ cover s (sub hs)⟩

private theorem empty (a b i j) : fits a b i j ∅ := ⟨∅,∅,by simp,by simp,by simp⟩

private theorem grid_fails (a b A B : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℕ)
    (mem : ∀ i ≤ A, ∀ j ≤ B, f i j ∈ S)
    (short : ∀ i ≤ A, ∀ j ≤ B, ∀ k ≤ A, ∀ l ≤ B, i < k → j ≤ l → f i j + a < f k l)
    (long : ∀ i ≤ A, ∀ j ≤ B, ∀ k ≤ A, ∀ l ≤ B, i ≤ k → j < l → f i j + b < f k l) : ¬fits a b
        A B S := by
  intro ⟨U,V,cu,cv,cover⟩
  let rec go (u v : Finset ℕ) : ∀ i≤A,∀ j≤B, u.card+i≤A → v.card+j≤B →
      (∀ k, i≤k → k≤A → ∀ l, j≤l → l≤B → (∃ x∈u,x≤f k l ∧ f k l≤x+a) ∨
        (∃ y∈v,y≤f k l ∧ f k l≤y+b)) → False := by
    intro i hi j hj siz siz' cov
    rcases cov i le_rfl hi j le_rfl hj with ⟨x,xu,xp,_⟩|⟨y,yv,yp,_⟩
    · have drop := card_erase_of_mem xu; have pos := card_pos.mpr ⟨x,xu⟩
      apply go (u.erase x) v (i+1) (by omega) j hj (by omega) siz'
      intro k ik ka l jl lb; rcases cov k (by omega) ka l jl lb with ⟨z,zu,zp,pz⟩|alt
      · left; refine ⟨z,mem_erase.mpr ⟨?_,zu⟩,zp,pz⟩; intro e
        have dist := short i hi j hj k ka l lb (by omega) jl; omega
      · exact Or.inr alt
    · have drop := card_erase_of_mem yv; have pos := card_pos.mpr ⟨y,yv⟩
      apply go u (v.erase y) i hi (j+1) (by omega) siz (by omega)
      intro k ik ka l jl lb; rcases cov k ik ka l (by omega) lb with alt|⟨z,zv,zp,pz⟩
      · exact Or.inl alt
      · right; refine ⟨z,mem_erase.mpr ⟨?_,zv⟩,zp,pz⟩; intro e
        have dist := long i hi j hj k ka l lb ik (by omega); omega
  termination_by u.card+v.card
  decreasing_by all_goals omega
  exact go U V 0 (by omega) 0 (by omega) (by omega) (by omega) (fun k _ ka l _ lb ↦ cover _
      (mem k ka l lb))

/-- **Failure of a two-width repair budget has a rectangular witness on the line.**
Take two distinct widths $a<b$ and budgets $A≥2$, $B≥1$ on a finite set of marked
integer sites. Cover failure is equivalent to the presence of a grid of marked sites
indexed from $(0,0)$ through $(A,B)$. Increasing the short coordinate while not
decreasing the long one advances by more than $a$; increasing the long coordinate
while not decreasing the short one advances by more than $b$. Incomparable grid
indices can reuse a site. In particular every failure already occurs on a subset
of at most $(A+1)(B+1)$ sites. No common start order for the two repair types is fixed.
The proof does not need distinct widths, a minimum of two short repairs, or a positive
long budget; they specify the mixed-inventory regime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan treats worst-case corruptions of a word. The ordered-grid
certificate for heterogeneous burst coverage is proved here. -/
theorem witness (S : Finset ℕ) (a b A B : ℕ) (_width : a < b) (_short : 2 ≤ A) (_long : 0 < B) :
    let grid := fun (f : ℕ → ℕ → ℕ) ↦ (∀ i≤A,∀ j≤B,f i j∈S) ∧
      (∀ i≤A,∀ j≤B,∀ k≤A,∀ l≤B,i<k → j≤l → f i j+a<f k l) ∧
      (∀ i≤A,∀ j≤B,∀ k≤A,∀ l≤B,i≤k → j<l → f i j+b<f k l)
    (¬fits a b A B S ↔ ∃ f,grid f) ∧ (¬fits a b A B S →
      ∃ T ⊆ S,T.card≤(A+1)*(B+1) ∧ ¬fits a b A B T) := by
  classical
  intro grid
  have make (no : ¬fits a b A B S) : ∃ f,grid f := by
    let P := fun x ↦ S.filter (·≤x)
    have ne : S.Nonempty := by by_contra! e; rw [e] at no; exact no (empty ..)
    let bad := fun i j ↦ S.filter (fun x ↦ ¬fits a b i j (P x))
    have existsBad (i j) (l : i≤A) (r : j≤B) : (bad i j).Nonempty := by
      let z := S.max' ne; refine ⟨z,mem_filter.mpr ⟨S.max'_mem ne,?_⟩⟩; intro h
      exact no (mono h (fun x hx ↦ mem_filter.mpr ⟨hx,S.le_max' _ hx⟩) l r)
    let f := fun i j ↦ if e : (bad i j).Nonempty then (bad i j).min' e else 0
    have fm {i j} (l : i≤A) (r : j≤B) : f i j∈S ∧ ¬fits a b i j (P (f i j)) := by
      dsimp only [f]; rw [dite_eq_left (existsBad _ _ l r)]; exact mem_filter.mp (min'_mem ..)
    have before {i j} (l : i≤A) (r : j≤B) : fits a b i j (S.filter (·<f i j)) := by
      let T := S.filter (·<f i j); by_cases e : T.Nonempty
      · let z := T.max' e; have zm := mem_filter.mp (show z∈T from T.max'_mem e)
        have ok : fits a b i j (P z) := by
          by_contra nt; have hz : z∈bad i j := mem_filter.mpr ⟨zm.1,nt⟩
          have bound : f i j ≤ z := by
            dsimp only [f]
            rw [dite_eq_left (existsBad _ _ l r)]
            exact min'_le _ _ hz
          exact zm.2.not_ge bound
        exact mono ok (fun s hs ↦ mem_filter.mpr ⟨(mem_filter.mp hs).1,T.le_max' _ hs⟩) le_rfl
            le_rfl
      · change fits a b i j T; rw [not_nonempty_iff_eq_empty.mp e]; exact empty ..
    refine ⟨f,fun i l j r ↦ (fm l r).1,?_,?_⟩
    · intro i ia j jb k ka l lb ik jl; by_contra! miss
      obtain ⟨U,V,cu,cv,cover⟩ := before ia jb; apply (fm ka lb).2
      refine ⟨insert (f i j) U,V,(card_insert_le ..).trans (by omega),cv.trans jl,?_⟩
      intro s hs; obtain ⟨inS,bd⟩ := mem_filter.mp hs; by_cases e : s<f i j
      · rcases cover s (mem_filter.mpr ⟨inS,e⟩) with ⟨x,hx,c⟩|z
        · exact Or.inl ⟨x,mem_insert_of_mem hx,c⟩
        · exact Or.inr z
      · exact Or.inl ⟨_,mem_insert_self ..,by omega,by omega⟩
    · intro i ia j jb k ka l lb ik jl; by_contra! miss
      obtain ⟨U,V,cu,cv,cover⟩ := before ia jb; apply (fm ka lb).2
      refine ⟨U,insert (f i j) V,cu.trans ik,(card_insert_le ..).trans (by omega),?_⟩
      intro s hs; obtain ⟨inS,bd⟩ := mem_filter.mp hs; by_cases e : s<f i j
      · rcases cover s (mem_filter.mpr ⟨inS,e⟩) with z|⟨x,hx,c⟩
        · exact Or.inl z
        · exact Or.inr ⟨x,mem_insert_of_mem hx,c⟩
      · exact Or.inr ⟨_,mem_insert_self ..,by omega,by omega⟩
  refine ⟨⟨make,fun ⟨f,h⟩ ↦ grid_fails a b A B S f h.1 h.2.1 h.2.2⟩,fun no ↦ ?_⟩
  obtain ⟨f,mem,left,right⟩ := make no
  let R := (range (A+1)) ×ˢ (range (B+1)); let T := R.image (fun t ↦ f t.1 t.2)
  have mT : ∀ i≤A,∀ j≤B,f i j∈T := fun i ia j jb ↦ mem_image.mpr
    ⟨(i,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩
  refine ⟨T,?_,?_,grid_fails a b A B T f mT left right⟩
  · intro x hx; obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_product.mp h
    exact mem _ (Nat.le_of_lt_succ (mem_range.mp u)) _ (Nat.le_of_lt_succ (mem_range.mp v))
  · exact card_image_le.trans (by simp [R])

end MathlibExt.InformationTheory.TwoBurstBudgetObstruction
