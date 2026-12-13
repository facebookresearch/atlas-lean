/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Unknown depth in isolated-tag sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing and bucket collisions, pp. 66–67. Vadhan discusses bucket collisions in a
static directory. The three separately normalized isolation arms and their joint calibration are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.IsolatedTagCrowdDepth
open Finset

/-- **Raw tagged-address mass after an isolation test.** The tag and each of $n$
competitors are independent draws from the same address law. If the tag survives all
competitors, multiply its reporting probability by a positive label-dependent gain.
Separate normalizations of these readouts may be unknown.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing and bucket collisions, pp. 66–67. Vadhan investigates collisions of static
hash addresses. This isolated-tag experiment with unknown population depth is defined here. -/
def mass (p e : ℝ) (n : ℕ) := e*p*(1-p)^n

/-- **An unopposed arm and two consecutive isolation arms recover the hidden crowd depth.**
Assume each candidate address law on the finite label set is normalized and strictly interior
and the reference reporting gains are positive. The comparison gains are forced positive by the
fit. The reference law takes two different values at named labels. If each of the three
histogram shapes is equal up to its own positive scale (zero, unknown $n$, and $n+1$
competitors), the two laws and depths coincide and the gains differ only by one common positive
multiple. These conditions also suffice. A uniform address law would give no depth information
from shapes alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing and bucket collisions, pp. 66–67. Vadhan uses hash collision
probabilities. Joint recovery of an unknown competitor count and relative label efficiencies is
proved here. -/
theorem fibers {I : Type*} [Fintype I] (p q e f : I → ℝ) (n m : ℕ) (a b : I)
    (pp : ∀ i, 0 < p i ∧ p i < 1) (pq : ∀ i, 0 < q i ∧ q i < 1)
    (ep : ∀ i, 0 < e i) (s : ∑ i, p i = 1) (t : ∑ i, q i = 1)
    (diff : p a ≠ p b) :
    let arm := fun h k ↦ ∃ c : ℝ,0<c ∧ ∀ i,mass (q i) (f i) k=c*mass (p i) (e i) h
    (arm 0 0 ∧ arm n m ∧ arm (n+1) (m+1)) ↔ p=q ∧ n=m ∧ ∃ c : ℝ,0<c ∧ ∀ i,f i=c*e i := by
  intro arm; constructor
  · rintro ⟨⟨c,cp,base⟩,⟨u,up,old⟩,⟨v,_,next⟩⟩
    have rel i : u*(1-q i)=v*(1-p i) := by
      have h := next i; simp only [mass,pow_succ,mul_assoc] at h; have k := old i
      dsimp [mass] at k
      apply mul_right_cancel₀
        (mul_pos (mul_pos (ep i) (pp i).1) (pow_pos (sub_pos.mpr (pp i).2) n)).ne'
      linear_combination h-(1-q i)*k
    have zz := sum_congr (s₁ := univ) rfl (fun i _ ↦ rel i)
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,s,t] at zz
    have big : 1 < ∑ _ : I,(1:ℝ) := by
      have h := sum_lt_sum (s := univ) (fun i _ ↦ (pp i).2.le) ⟨a,mem_univ _,(pp a).2⟩; rwa [s] at h
    have uv := mul_right_cancel₀ (sub_pos.mpr big).ne' zz
    have eq : p=q := by
      funext i; have h := rel i; rw [← uv] at h; have k := mul_left_cancel₀ up.ne' h; linarith
    subst q
    have gains i : f i=c*e i := by
      apply mul_right_cancel₀ (pp i).1.ne'; simpa [mass,mul_assoc] using base i
    have powers i : c*(1-p i)^m=u*(1-p i)^n := by
      apply mul_right_cancel₀ (mul_pos (ep i) (pp i).1).ne'; have h := old i
      rw [mass,mass,gains] at h; linear_combination h
    let x := 1-p a; let y := 1-p b
    have E : (x/y)^m=(x/y)^n := by
      rw [div_pow,div_pow]; have py : y≠0 := (sub_pos.mpr (pp b).2).ne'
      apply (div_eq_div_iff (pow_ne_zero _ py) (pow_ne_zero _ py)).mpr
      apply mul_left_cancel₀ cp.ne'
      dsimp [x,y]; linear_combination (1-p b)^n*powers a-(1-p a)^n*powers b
    have mn := pow_right_injective₀ (div_pos (sub_pos.mpr (pp a).2) (sub_pos.mpr (pp b).2))
      (by
        intro h; have k := (div_eq_one_iff_eq (sub_pos.mpr (pp b).2).ne').mp h
        apply diff; linarith) E
    exact ⟨rfl,mn.symm,c,cp,gains⟩
  · rintro ⟨rfl,rfl,c,cp,h⟩; have obs k : arm k k := ⟨c,cp,fun i ↦ by rw [h]; unfold mass; ring⟩
    exact ⟨obs _,obs _,obs _⟩

end MathlibExt.Probability.IsolatedTagCrowdDepth
