/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **One pooled origin share resolves per-name reversals in two anonymous match surveys.**
At each name the odds for supplier one against supplier two are positive. Two independent
records of that name are compared; the only answer is whether their suppliers agree. In a
second survey all supplier-one odds are multiplied by one unknown factor greater than one.
The baseline name masses are positive and known on a finite nonempty roster. Also observe
the pooled baseline share of supplier one, not its individual name labels. The two agreement
profiles and this one share recover every baseline odds ratio. They recover the multiplier
unless the odds are constant over names: in that case the only other possible multiplier
has product with the first equal to the inverse squared common odds, and it too must be
greater than one. The algebra needs no normalization of the common positive name weights.
The regression counts anonymous agreement tickets for two nonconstant mechanisms with both
profiles identical but different pooled baseline shares.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite draws. The
pooled-share orientation and the residual multiplier ambiguity are derived here. -/
theorem anonymous_origin_tilt_share {I : Type*} [Fintype I] [Nonempty I]
    (a A w : I → ℝ) (t T : ℝ) (p : ∀ i, 0 < a i ∧ 0 < A i ∧ 0 < w i) (pt : 1 < t) (pT : 1 < T) :
    let agree := fun x : ℝ => (1+x^2)/(1+x)^2
    let share := fun (x : I → ℝ) => ∑ i,w i*(x i/(1+x i))
    (share a=share A ∧ (∀ i,agree (a i)=agree (A i)) ∧ (∀ i,agree (t*a i)=agree (T*A i))) ↔
      a=A ∧ (t=T ∨ ∃ c>0,(∀ i,a i=c) ∧ t*T*c^2=1) := by
  intro agree share; have ht := zero_lt_one.trans pt; have hT := zero_lt_one.trans pT
  have fold x y (px : 0<x) (py : 0<y) : agree x=agree y ↔ x=y ∨ x*y=1 := by
    dsimp only [agree]; rw [div_eq_div_iff (sq_pos_of_pos (add_pos zero_lt_one px)).ne'
      (sq_pos_of_pos (add_pos zero_lt_one py)).ne']
    have fact : (1+x^2)*(1+y)^2-(1+y^2)*(1+x)^2=2*(x-y)*(x*y-1) := by ring
    constructor
    · intro e; rw [e,sub_self,eq_comm,mul_eq_zero] at fact
      rcases fact with l|r
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (by norm_num)))
      · exact Or.inr (sub_eq_zero.mp r)
    · rintro (rfl|e); · rfl
      rw [e,sub_self,mul_zero] at fact; exact sub_eq_zero.mp fact
  have mono (x y : ℝ) (px : 0<x) (py : 0<y) : x/(1+x)≤y/(1+y) ↔ x≤y := by
    rw [div_le_div_iff₀ (add_pos zero_lt_one px) (add_pos zero_lt_one py)]; constructor <;>
      intro h <;> linarith only [h,mul_comm x y]
  constructor
  · rintro ⟨mean,base,next⟩
    have more : T<t*T := by simpa using mul_lt_mul_of_pos_right pt hT
    have one := pT.trans more
    have line i (ne : a i≠A i) : t*a i=T*A i := by
      have inv := ((fold _ _ (p i).1 (p i).2.1).mp (base i)).resolve_left ne
      have e := (fold _ _ (mul_pos ht (p i).1) (mul_pos hT (p i).2.1)).mp (next i)
      rcases e with h|h; · exact h
      exfalso; apply one.ne'; linear_combination h-(t*T)*inv
    have pin (u v : I → ℝ) (pos : ∀ i,0<u i ∧ 0<v i) (le : ∀ i,u i≤v i)
        (eq : share u=share v) : u=v := by
      have allLe i : w i*(u i/(1+u i))≤w i*(v i/(1+v i)) :=
        mul_le_mul_of_nonneg_left ((mono _ _ (pos i).1 (pos i).2).mpr (le i)) (p i).2.2.le
      funext j; apply le_antisymm (le j)
      have exactSum := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => allLe i)).mp eq
      exact (mono _ _ (pos j).2 (pos j).1).mp ((mul_left_cancel₀ (p j).2.2.ne'
        (exactSum j (mem_univ j))).symm.le)
    have same : a=A := by
      rcases le_total t T with l|l
      · apply (pin A a (fun i => ⟨(p i).2.1,(p i).1⟩) _ mean.symm).symm
        intro i; by_cases h : a i=A i; · exact h.symm.le
        exact (mul_le_mul_iff_right₀ ht).mp
          ((mul_le_mul_of_nonneg_right l (p i).2.1.le).trans_eq (line i h).symm)
      · apply pin a A (fun i => ⟨(p i).1,(p i).2.1⟩) _ mean
        intro i; by_cases h : a i=A i; · exact h.le
        exact (mul_le_mul_iff_right₀ hT).mp
          ((mul_le_mul_of_nonneg_right l (p i).1.le).trans_eq (line i h))
    subst A; refine ⟨rfl,?_⟩; by_cases e : t=T; · exact Or.inl e
    let o : I := Classical.choice inferInstance
    have law i : t*T*(a i)^2=1 := by
      rcases (fold _ _ (mul_pos ht (p i).1) (mul_pos hT (p i).1)).mp (next i) with l|h
      · exact False.elim (e (mul_right_cancel₀ (p i).1.ne' l))
      · linear_combination h
    refine Or.inr ⟨a o,(p o).1,?_,law o⟩; intro i
    apply (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn (p i).1.le (p o).1.le
    exact mul_left_cancel₀ (mul_pos ht hT).ne' ((law i).trans (law o).symm)
  · rintro ⟨rfl,h⟩; refine ⟨rfl,fun _ => rfl,?_⟩; intro i
    rcases h with rfl|⟨c,_,same,eq⟩; · rfl
    apply (fold _ _ (mul_pos ht (p i).1) (mul_pos hT (p i).1)).mpr; right; rw [same i]
    linear_combination eq

end MathlibExt.Probability
