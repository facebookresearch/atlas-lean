/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem complements (n : ℕ) (a : ℕ → ℝ) (box : ∀ i < n, a i ∈ Set.Icc (0 : ℝ) 1) :
    1-(∏ i∈range n,a i)≤∑ i∈range n,(1-a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (fun i h => box i (by omega))
    have cap : (∏ i∈range n,a i)≤1 := prod_le_one₀ (fun i hi => (box i (by
      have := mem_range.mp hi; omega)).1)
      (fun i hi => (box i (by have := mem_range.mp hi; omega)).2)
    have add := mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr (box n (by omega)).2)
    rw [prod_range_succ,sum_range_succ]; linarith only [old,add]

/-- **Independent order limits impose a sharp extra floor on the chance of any trade.**
On the price grid $0,\ldots,n$, a seller has a random minimum and an independent buyer
has a random maximum. The posted-price success frequencies $t_i$ are positive. Write
$w_i=\min(t_i,t_{i+1})$, and choose a boundary $j$ with smallest $w_i$. Let $P$ be the
product of the observed quote frequencies and $Q$ the product of the $w_i$. The quotes
are feasible exactly when $P\le Q$. Among all independent pairs fitting the quotes,
the least probability that some price works is the sum of the quote frequencies minus
the sum of the $w_i$, plus $w_j(1-P/Q)$. This bound is attained by a pair whose joint
success at adjacent prices equals $w_i$ everywhere except at $j$, where it equals
$w_jP/Q$. Here $F_i$ is the chance the seller accepts $i$ and $G_i$ the chance the buyer
accepts it. The formula counts each nonempty interval of jointly accepted prices once.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, introduction to Chapter 8, p. 207, for the product distribution
$\pi_1 \otimes \pi_2$ of the independent seller floor and buyer ceiling. The feasible quote
curves and sharp total tradeability bound are proved here. -/
theorem quoted_tradeability_floor (n j : ℕ) (t : ℕ → ℝ) (live : ∀ i ≤ n, 0 < t i) (jp : j < n)
    (cheapest : ∀ i < n, min (t j) (t (j + 1)) ≤ min (t i) (t (i + 1))) :
    let w := fun i => min (t i) (t (i+1))
    let P := t 0*∏ i∈range n,t (i+1); let Q := ∏ i∈range n,w i; let d := P/Q
    let fit := fun F G : ℕ → ℝ => F n=1 ∧ G 0=1 ∧
      (∀ i≤n,0<F i ∧ 0<G i ∧ F i*G i=t i) ∧ (∀ i<n,F i≤F (i+1) ∧ G (i+1)≤G i)
    let value := fun F G : ℕ → ℝ => (∑ i∈range (n+1),t i)-∑ i∈range n,F i*G (i+1)
    ((∃ F G,fit F G) ↔ P≤Q) ∧
      (P≤Q → ∃ F G,fit F G ∧ (∀ i<n,F i*G (i+1)=if i=j then w i*d else w i) ∧
        IsLeast {v : ℝ | ∃ A B,fit A B ∧ v=value A B}
          ((∑ i∈range (n+1),t i)-(∑ i∈range n,w i)+w j*(1-d))) := by
  classical
  intro w P Q d fit value
  have pw i (h : i<n) : 0<w i := lt_min (live i h.le) (live _ (by omega))
  have pQ : 0<Q := prod_pos (fun i hi => pw _ (mem_range.mp hi))
  have pP : 0<P := mul_pos (live _ (by omega)) (prod_pos (fun i hi => live _
    (Nat.succ_le_of_lt (mem_range.mp hi))))
  have pd : 0<d := div_pos pP pQ
  have extract F G (ok : fit F G) :
      (∀ i<n,0<F i*G (i+1) ∧ F i*G (i+1)≤w i) ∧ (∏ i∈range n,F i*G (i+1))=P := by
    obtain ⟨f,g,vals,step⟩ := ok; constructor
    · intro i hi; have v := vals i hi.le; have z := vals (i+1) (by omega)
      refine ⟨mul_pos v.1 z.2.1,le_min ?_ ?_⟩
      · rw [←v.2.2]; exact mul_le_mul_of_nonneg_left (step _ hi).2 v.1.le
      · rw [←z.2.2]; exact mul_le_mul_of_nonneg_right (step _ hi).1 z.2.1.le
    · have id := prod_congr (s₁:=range n) rfl (fun i (hi : i∈range n) => (vals (i+1)
          (by have := mem_range.mp hi; omega)).2.2)
      have z := prod_range_succ' F n; rw [prod_range_succ,f,mul_one] at z
      dsimp only [P]
      rw [←id,prod_mul_distrib,prod_mul_distrib,←(vals 0 (by omega)).2.2,g,mul_one,z]; ring
  have build (y : ℕ → ℝ) (valid : ∀ i<n,0<y i ∧ y i≤w i) (mass : (∏ i∈range n,y i)=P) :
      ∃ F G,fit F G ∧ ∀ i<n,F i*G (i+1)=y i := by
    let F := fun i : ℕ => Nat.rec (motive := fun _ => ℝ) (t 0) (fun k a => a*t (k+1)/y k) i
    let G := fun i => t i/F i
    have fs k : F (k+1)=F k*t (k+1)/y k := rfl
    have pos k (hk : k≤n) : 0<F k := by
      induction k with
      | zero => exact live _ (by omega)
      | succ k ih => exact div_pos (mul_pos (ih (by omega)) (live _ hk)) (valid k (by omega)).1
    have product k (hk : k≤n) : F k*(∏ i∈range k,y i)=t 0*(∏ i∈range k,t (i+1)) := by
      induction k with
      | zero => simp [F]
      | succ k ih =>
        have z := ih (by omega); have ne := (valid k (by omega)).1.ne'
        rw [prod_range_succ,prod_range_succ,fs]; field_simp; linear_combination t (k+1)*z
    have z := product n le_rfl; change F n*(∏ i∈range n,y i)=P at z; rw [mass] at z
    have endF : F n=1 := by apply (mul_right_cancel₀ pP.ne'); simpa using z
    have val k (hk : k≤n) : F k*G k=t k := mul_div_cancel₀ _ (pos k hk).ne'
    have common i (hi : i<n) : F i*G (i+1)=y i := by
      have ne := (pos i hi.le).ne'; have yne := (valid i hi).1.ne'
      have tne := (live (i+1) (by omega)).ne'
      dsimp only [G]; rw [fs]; field_simp
    refine ⟨F,G,⟨endF,div_self (live 0 (by omega)).ne',?_,?_⟩,common⟩
    · intro i hi; exact ⟨pos i hi,div_pos (live i hi) (pos i hi),val i hi⟩
    · intro i hi; have v := valid i hi; have y1 := v.2.trans (min_le_left ..)
      have y2 := v.2.trans (min_le_right ..); constructor
      · rw [fs]; exact (le_div_iff₀ v.1).mpr (mul_le_mul_of_nonneg_left y2 (pos i hi.le).le)
      · apply (mul_le_mul_iff_right₀ (pos i hi.le)).mp; rw [common i hi,val i hi.le]; exact y1
  have achieve (cap : P≤Q) : ∃ F G,fit F G ∧
      ∀ i<n,F i*G (i+1)=if i=j then w i*d else w i := by
    let y := fun i => w i*(if i=j then d else 1)
    have rangeD : d≤1 := (div_le_one pQ).mpr cap
    have v i (hi : i<n) : 0<y i ∧ y i≤w i := by
      dsimp only [y]; split_ifs <;> first | exact ⟨mul_pos (pw i hi) pd,
        mul_le_of_le_one_right (pw i hi).le rangeD⟩ | simpa using pw i hi
    have total : (∏ i∈range n,y i)=P := by
      dsimp only [y]; rw [prod_mul_distrib,prod_ite_eq' (range n) j (fun _ => d)]
      rw [ite_eq_left (mem_range.mpr jp)]; exact mul_div_cancel₀ _ pQ.ne'
    obtain ⟨F,G,h,edges⟩ := build y v total
    have raw i (hi : i<n) : F i*G (i+1)=if i=j then w i*d else w i := by
      rw [edges i hi]; dsimp only [y]; split_ifs <;> simp
    exact Exists.intro F (Exists.intro G (And.intro h raw))
  constructor
  · constructor
    · rintro ⟨F,G,h⟩; obtain ⟨ok,prod⟩ := extract F G h; rw [←prod]
      exact prod_le_prod₀ (fun i hi => (ok i (mem_range.mp hi)).1.le)
        (fun i hi => (ok i (mem_range.mp hi)).2)
    · intro cap; obtain ⟨F,G,h,_⟩ := achieve cap; exact ⟨F,G,h⟩
  · intro cap; obtain ⟨F,G,h,raw⟩ := achieve cap
    let target := (∑ i∈range (n+1),t i)-(∑ i∈range n,w i)+w j*(1-d)
    have gap U V (v : fit U V) : target≤value U V := by
      obtain ⟨ok,prod⟩ := extract U V v
      let f := fun i => U i*V (i+1)/w i
      have box i (hi : i<n) : f i∈Set.Icc (0:ℝ) 1 :=
        ⟨(div_pos (ok i hi).1 (pw i hi)).le,(div_le_one (pw i hi)).mpr (ok i hi).2⟩
      have sum := complements n f box; have id : (∏ i∈range n,f i)=d := by
        dsimp only [f,d,Q]; rw [prod_div_distrib,prod]
      rw [id] at sum; have lower := mul_le_mul_of_nonneg_left sum (pw j jp).le
      rw [mul_sum] at lower
      have upper := sum_le_sum (s:=range n) fun i hi => mul_le_mul_of_nonneg_right
        (cheapest i (mem_range.mp hi)) (sub_nonneg.mpr (box i (mem_range.mp hi)).2)
      have decomp i (hi : i∈range n) : w i*(1-f i)=w i-U i*V (i+1) := by
        dsimp only [f]; field_simp [(pw i (mem_range.mp hi)).ne']
      have z := sum_congr rfl decomp; rw [sum_sub_distrib] at z
      change _≤∑ i∈range n,w i*(1-f i) at upper
      dsimp only [target,value]; linarith only [lower,upper,z]
    have att : value F G=target := by
      have edge i (hi : i∈range n) : F i*G (i+1)=w i-(if i=j then w j*(1-d) else 0) := by
        rw [raw i (mem_range.mp hi)]; split_ifs with eq; · subst i; ring
        · ring
      have z := sum_congr rfl edge
      rw [sum_sub_distrib,sum_ite_eq' (range n) j (fun _ => w j*(1-d)),
        ite_eq_left (mem_range.mpr jp)] at z; dsimp only [value,target]; linarith only [z]
    exact ⟨F,G,h,raw,⟨⟨F,G,h,att.symm⟩,fun _ ⟨U,V,v,e⟩ => e ▸ gap U V v⟩⟩

end MathlibExt.Probability
