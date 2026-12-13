/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private def bin {n : ℕ} (x : Fin n → ℤ) (D : Fin n → Fin n → ℤ) (v : ℤ) :=
  ∑ z : Fin n × Fin n,if z.1<z.2 ∧ x z.1+x z.2=v then D z.1 z.2 else 0

private theorem isolated {n : ℕ} (x : Fin n → ℤ) (D : Fin n → Fin n → ℤ) (i j : Fin n)
    (ij : i < j) (other : ∀ u v : Fin n, u < v → x u + x v = x i + x j →
      (u,v) ≠ (i,j) → D u v = 0) (zero : ∀ z, bin x D z = 0) : D i j = 0 := by
  have h := zero (x i+x j); unfold bin at h
  rw [sum_eq_single (i,j)] at h
  · simpa [ij] using h
  · rintro ⟨u,v⟩ _ ne; split_ifs with test
    · exact other u v test.1 test.2 ne
    · rfl
  · simp

private theorem twoBands {n : ℕ} (x : Fin n → ℤ) (inj : Function.Injective x)
    (D : Fin n → Fin n → ℤ) (sym : ∀ i j, D i j = D j i) (rows : ∀ i, (∑ j, D i j) = 0)
    (s t : ℤ) (st : s < t) (band : ∀ i j, D i j ≠ 0 → x i + x j = s ∨ x i + x j = t) :
    ∀ i j,D i j=0 := by
  classical
  have both (i j : Fin n) (ne : D i j≠0) (a b : ℤ)
      (h : ∀ l,D i l≠0 → x i+x l=a ∨ x i+x l=b) : ∃ l,D i l≠0 ∧ x i+x l=a := by
    by_contra! no
    have bj : x i+x j=b := (h j ne).resolve_left (no j ne)
    have unique (l : Fin n) (neq : l≠j) : D i l=0 := by
      by_contra bad
      have bl := (h l bad).resolve_left (no l bad)
      exact neq (inj (by omega))
    have z := rows i; rw [sum_eq_single j (fun l _ neq => unique l neq) (by simp)] at z; exact ne z
  by_contra! fail
  obtain ⟨a,b,ne⟩ := fail
  let V := univ.filter (fun i => ∃ j,D i j≠0)
  have member {i j} (h : D i j≠0) : i∈V := mem_filter.mpr ⟨mem_univ _,j,h⟩
  obtain ⟨i,hi,least⟩ := exists_min_image V x ⟨a,member ne⟩
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  obtain ⟨l,hl,large⟩ := both i j hj t s (fun z h => (band _ _ h).symm)
  have rev : D l i≠0 := by rwa [sym l i]
  obtain ⟨v,hv,small⟩ := both l i rev s t (band l)
  have back : D v l≠0 := by rwa [sym v l]
  have bound := least v (member back); omega

private theorem fiveCases (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert

private theorem outside (x : Fin 5 → ℤ) (ord : StrictMono x) (D : Fin 5 → Fin 5 → ℤ)
    (bins : ∀ z, bin x D z = 0) : D 0 1=0 ∧ D 0 2=0 ∧ D 2 4=0 ∧ D 3 4=0 := by
  have a := ord (by decide : (0:Fin 5)<1); have b := ord (by decide : (1:Fin 5)<2)
  have c := ord (by decide : (2:Fin 5)<3); have d := ord (by decide : (3:Fin 5)<4)
  refine ⟨isolated x D 0 1 (by decide) ?_ bins,isolated x D 0 2 (by decide) ?_ bins,
    isolated x D 2 4 (by decide) ?_ bins,isolated x D 3 4 (by decide) ?_ bins⟩
  all_goals
    intro u v uv eq ne
    rcases fiveCases u with rfl|rfl|rfl|rfl|rfl <;>
        rcases fiveCases v with rfl|rfl|rfl|rfl|rfl <;>
      first | exact False.elim (ne rfl) | (exfalso; revert uv; decide) | omega

/-- **Counts of endpoints and pair prices determine a five-tag order book but not a six-tag one.**
Each ticket is an unordered pair of distinct tags, with different posted integer prices
for different tags. One report records the total price of the pair. A separate marginal
report samples an endpoint by a fair coin and records its name. With five tags, knowing
the resulting price histogram and all named endpoint counts determines every pair count,
even when different pairs have the same total. Equivalently, any symmetric signed
difference table with zero diagonal and both reports zero vanishes. For any number of tags,
if all but two total prices are itemized the named margins alone recover the missing cells.
This two-price assertion even permits diagonal pairs. With six consecutive
tag prices, strictly positive counts on all distinct pairs can differ from two tickets
per pair while preserving every endpoint and price count. In the example even itemizing
every total other than three, five and seven does not distinguish the books.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the fair endpoint choice independent of
the ticket. Recovery with two redacted prices and the five-to-six tag transition are proved
here. -/
theorem five_tag_price_book_threshold :
    let read := fun {n : ℕ} (x : Fin n → ℤ) (D : Fin n → Fin n → ℤ) (v : ℤ) =>
      ∑ z : Fin n × Fin n,if z.1<z.2 ∧ x z.1+x z.2=v then D z.1 z.2 else 0
    (∀ n (x : Fin n → ℤ) (D : Fin n → Fin n → ℤ),Function.Injective x →
      (∀ i j,D i j=D j i) → (∀ i,(∑ j,D i j)=0) → ∀ s t : ℤ,s<t →
      (∀ i j,D i j≠0 → x i+x j=s ∨ x i+x j=t) → ∀ i j,D i j=0) ∧
    (∀ (x : Fin 5 → ℤ) (D : Fin 5 → Fin 5 → ℤ),StrictMono x → (∀ i j,D i j=D j i) →
      (∀ i,D i i=0) → (∀ i, (∑ j,D i j)=0) → (∀ v,read x D v=0) → ∀ i j,D i j=0) ∧
      ∃ W : Fin 6 → Fin 6 → ℤ,(∀ i,W i i=0 ∧ (∑ j,W i j)=10) ∧
        (∀ i j,W i j=W j i ∧ (i≠j → 0<W i j)) ∧ W 0 3≠2 ∧
        (∀ i j : Fin 6,i≠j → i.val+j.val∉({3,5,7}:Finset ℕ) → W i j=2) ∧
        ∀ v : Fin 11,read (fun i : Fin 6 => (i.val:ℤ)) W v.val=
          read (fun i : Fin 6 => (i.val:ℤ)) (fun i j => if i=j then 0 else 2) v.val := by
  intro read; refine ⟨fun n x D inj sym row s t st h => twoBands x inj D sym row s t st h,?_⟩
  constructor
  · intro x D ord sym diag rows sums
    have a := ord (by decide : (0:Fin 5)<1); have b := ord (by decide : (1:Fin 5)<2)
    have c := ord (by decide : (2:Fin 5)<3); have d := ord (by decide : (3:Fin 5)<4)
    obtain ⟨h01,h02,h24,h34⟩ := outside x ord D sums
    have row (i : Fin 5) : D i 0+D i 1+D i 2+D i 3+D i 4=0 := by
      have e := rows i; simp [Fin.sum_univ_succ] at e; linarith only [e]
    have e0 := row 0; have e1 := row 1; have e2 := row 2; have e3 := row 3; have e4 := row 4
    rw [diag 0] at e0
    rw [diag 1,sym 1 0] at e1
    rw [diag 2,sym 2 0,sym 2 1] at e2
    rw [diag 3,sym 3 0,sym 3 1,sym 3 2] at e3
    rw [diag 4,sym 4 0,sym 4 1,sym 4 2,sym 4 3] at e4
    have h12 : D 1 2=0 := by
      omega
    have h23 : D 2 3=0 := by omega
    have h03 : D 0 3=0 := by
      apply isolated x D 0 3 (by decide) _ sums
      intro u v uv eq ne
      rcases fiveCases u with rfl|rfl|rfl|rfl|rfl <;>
        rcases fiveCases v with rfl|rfl|rfl|rfl|rfl <;>
        first | exact False.elim (ne rfl) | (exfalso; revert uv; decide) | assumption | omega
    have h04 : D 0 4=0 := by omega
    have h14 : D 1 4=0 := by omega
    have h13 : D 1 3=0 := by omega
    intro i j; fin_cases i <;> fin_cases j <;> first | apply diag | assumption | rwa [sym]
  · let plus : Fin 6 → Fin 6 := ![3,4,5,0,1,2]
    let minus : Fin 6 → Fin 6 := ![5,2,1,4,3,0]
    let W := fun i j => if i=j then (0:ℤ) else if j=plus i then 3 else if j=minus i then 1 else 2
    exact ⟨W,by decide⟩

end MathlibExt.Probability
