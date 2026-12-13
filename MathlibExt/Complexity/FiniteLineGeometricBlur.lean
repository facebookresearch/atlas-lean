/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **A finite line histogram has an interval of admissible symmetric geometric blur strengths.**
On bins $0,\dots,n$ with $n\ge1$ and a strictly positive observed histogram $g$, at strength $0\le
t<1$, a source at bin $j$ contributes its mass times $t^{|i-j|}$ to bin $i$. The left and right
recursions below sum those contributions, including the
source itself once in each direction. The inverse at an endpoint uses just two bins;
in the interior it uses both neighbors. Nonnegative inverse masses are necessary and
sufficient, and feasibility persists on reducing the blur strength. Window totals need
not be normalized before this test.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, represents a probability law by a density on the
cube. Feasibility under a symmetric geometric point-spread law on an ordered grid is proved
here. -/
theorem finite_line_geometric_blur (n : ℕ) (hn : 0 < n) (g : ℕ → ℝ) (pg : ∀ i ≤ n, 0 < g i) :
    let fits := fun t (x : ℕ → ℝ) => ∃ l r : ℕ → ℝ,l 0=x 0 ∧ r n=x n ∧
      (∀ i < n,l (i+1)=x (i+1)+t*l i ∧ r i=x i+t*r (i+1)) ∧ ∀ i≤n,g i=l i+r i-x i
    let U := fun (t : ℝ) i => if i=0 then g 0-t*g 1 else if i=n then g n-t*g (n-1)
      else (1+t^2)*g i-t*(g (i-1)+g (i+1))
    let ok := fun t => ∃ x : ℕ → ℝ,(∀ i≤n,0≤x i) ∧ fits t x
    (∀ t∈Set.Ico (0:ℝ) 1,∀ x,fits t x ↔ ∀ i≤n,x i=U t i/(1-t^2)) ∧
      (∀ t∈Set.Ico (0:ℝ) 1,ok t ↔ ∀ i≤n,0≤U t i) ∧
      ∀ s∈Set.Ico (0:ℝ) 1,∀ t∈Set.Icc (0:ℝ) s,ok s → ok t := by
  intro fits U ok
  have pos t (h : t∈Set.Ico (0:ℝ) 1) : 0<1-t^2 := by
    nlinarith only [mul_pos (sub_pos.mpr h.2) (show 0<1+t by linarith only [h.1])]
  have inv t (h : t∈Set.Ico (0:ℝ) 1) (x : ℕ → ℝ) : fits t x ↔ ∀ i≤n,x i=U t i/(1-t^2) := by
    let d := 1-t^2; have nz : d≠0 := (pos t h).ne'
    let L := fun i => if i=n then g n else (g i-t*g (i+1))/d
    let R := fun i => if i=0 then g 0 else (g i-t*g (i-1))/d
    have sum i (hi : i≤n) : L i+R i-g i=U t i/d := by
      dsimp only [L,R,U]; by_cases z : i=0
      · subst i; simp [show ¬0=n by omega]
      · by_cases e : i=n
        · subst i; simp [hn.ne']
        · simp only [ite_eq_right e,ite_eq_right z]; dsimp only [d]
          field_simp [(pos t h).ne']; ring
    have lr i (hi : i < n) : L i+t*R (i+1)=g i ∧ R (i+1)+t*L i=g (i+1) := by
      dsimp only [L,R,d]; rw [ite_eq_right hi.ne,ite_eq_right (by omega : i+1≠0),Nat.add_sub_cancel]
      constructor <;> field_simp [(pos t h).ne'] <;> ring
    constructor
    · rintro ⟨l,r,left,right,recurs,reads⟩
      have atEdge i (hi : i < n) : l i=L i ∧ r (i+1)=R (i+1) := by
        obtain ⟨a,b⟩ := recurs i hi; have w := reads i hi.le; have z := reads (i+1) (by omega)
        obtain ⟨j,k⟩ := lr i hi
        constructor <;> apply mul_left_cancel₀ nz <;> dsimp only [d]
        · linear_combination -w-b+t*z+t*a-j+t*k
        · linear_combination -z-a+t*w+t*b-k+t*j
      have allL i (hi : i≤n) : l i=L i := by
        rcases lt_or_eq_of_le hi with lt|e; · exact (atEdge i lt).1
        subst i; have v := reads n le_rfl; rw [right] at v
        dsimp only [L]; rw [ite_eq_left rfl]; linarith only [v]
      have allR i (hi : i≤n) : r i=R i := by
        cases i with
        | zero =>
          have v := reads 0 (by omega); rw [left] at v
          simpa [R] using (show r 0=g 0 by linarith only [v])
        | succ j => exact (atEdge j (by omega)).2
      intro i hi; rw [←sum _ hi,←allL _ hi,←allR _ hi]; linarith only [reads i hi]
    · intro vals; have eq i (hi : i≤n) : x i=L i+R i-g i := (vals i hi).trans (sum i hi).symm
      refine ⟨L,R,?_,?_,?_,?_⟩
      · rw [eq 0 (by omega)]; simp [R]
      · rw [eq n le_rfl]; simp [L]
      · intro i hi; rw [eq i hi.le,eq (i+1) (by omega)]
        exact ⟨by linarith only [(lr i hi).2],by linarith only [(lr i hi).1]⟩
      · intro i hi; rw [eq i hi]; ring
  have iff' t (h : t∈Set.Ico (0:ℝ) 1) : ok t ↔ ∀ i≤n,0≤U t i := by
    constructor
    · rintro ⟨x,p,f⟩ i hi; have v := p i hi; rw [(inv t h x).mp f i hi] at v
      simpa only [div_mul_cancel₀ _ (pos t h).ne'] using mul_nonneg v (pos t h).le
    · intro p; exact ⟨fun i => U t i/(1-t^2),fun i hi => div_nonneg (p i hi) (pos t h).le,
        (inv t h _).mpr (fun _ _ => rfl)⟩
  refine ⟨inv,iff',fun s hs t ht feasible => (iff' t ⟨ht.1,ht.2.trans_lt hs.2⟩).mpr ?_⟩
  intro i hi; have ref := (iff' s hs).mp feasible i hi
  dsimp only [U] at ref ⊢; split_ifs at ref ⊢ with z e
  · nlinarith only [ref,mul_nonneg (sub_nonneg.mpr ht.2) (pg 1 (by omega)).le]
  · nlinarith only [ref,mul_nonneg (sub_nonneg.mpr ht.2) (pg (n-1) (by omega)).le]
  · by_cases sz : s=0
    · have tz : t=0 := by linarith only [ht.1,ht.2,sz]
      rw [tz]; simpa using (pg i hi).le
    · have sp := lt_of_le_of_ne hs.1 (Ne.symm sz)
      have gap : 0≤(s-t)*(1-s*t)*g i := by
        have st : s*t < 1 := (mul_le_mul_of_nonneg_left ht.2 hs.1).trans_lt
          (by nlinarith only [pos s hs] : s*s < 1)
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr st.le)) (pg i hi).le
      apply nonneg_of_mul_nonneg_left _ sp; nlinarith only [gap,mul_nonneg ht.1 ref]

end MathlibExt.Probability
