/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A unit obtained from the dyadic prime in the field of square root of eighty-nine

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, final solutions](http://www.fen.bilkent.edu.tr/~franz/ant/ant-fa.pdf),
  Fall 2005, problem 4, p. 2.
-/

namespace MetaMathlibExt
open Ideal NumberField
open scoped NumberField

/-- **A dyadic principal ideal and a unit in the field of square root of eighty-nine.**
In the real quadratic field $K=\mathbb Q(\sqrt{89})$, put $w=(1+\sqrt{89})/2$ and let
$P=(2,w)$ in its ring of integers. Then $P=(4+w)$ and $P^3=(6-w)$. The quotient
$(4+w)^3/(6-w)$ is the unit $447+106w$, greater than one at the positive real embedding.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, final solutions](http://www.fen.bilkent.edu.tr/~franz/ant/ant-fa.pdf),
problem 4, p. 2, computes these principal ideals and this unit in $\mathbb Q(\sqrt{89})$. -/
public theorem sqrt_eighty_nine_dyadic_unit_identity {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (t : K) (ht : t ^ 2 = 89) (σ : K →+* ℝ) (hs : 0 < σ t) :
    ∃ w : 𝓞 K, (w:K)=(1+t)/2 ∧ let P := span ({2,w} : Set (𝓞 K))
      let u := 447+106*w
      P=span {4+w} ∧ P^3=span {6-w} ∧ IsUnit u ∧ 1<σ (u:K) ∧ (4+(w:K))^3/(6-w)=(u:K) := by
  have sf : Squarefree (89:ℤ) := (Int.prime_ofNat_iff.mpr (by decide : Nat.Prime 89)).squarefree
  let w : 𝓞 K := ⟨(1+t)/2,(mem_integralClosure_iff_of_sq_eq hK (m := 89) (by simpa using ht)
    sf (by decide) _).mpr ⟨0,1,by norm_num⟩⟩
  have hw : w^2=w+22 := by
    apply RingOfIntegers.ext; change ((1+t)/2)^2=(1+t)/2+22; linear_combination ht/4
  let u : 𝓞 K := 447+106*w
  have hu : IsUnit u := by
    apply isUnit_iff_exists_inv.mpr; refine ⟨106*w-553,?_⟩
    dsimp [u]; linear_combination 11236*hw
  have H : (4+w)^3=(6-w)*u := by dsimp [u]; linear_combination (w+119)*hw
  let P : Ideal (𝓞 K) := span {2,w}
  have h₂ : (2:𝓞 K) ∈ P := subset_span (by simp)
  have hP : P=span {4+w} := by
    apply le_antisymm
    · apply span_le.mpr; intro z hz; apply mem_span_singleton.mpr
      rcases hz with rfl|hz
      · exact ⟨w-5,by linear_combination -hw⟩
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨11-2*w,by linear_combination 2*hw⟩
    · apply (span_singleton_le_iff_mem _).mpr
      exact P.add_mem (by convert P.add_mem h₂ h₂ using 1; norm_num) (subset_span (by simp))
  have hP3 : P^3=span {6-w} := by
    rw [hP,Ideal.span_singleton_pow,H]; rw [← Ideal.span_singleton_mul_span_singleton]
    rw [Ideal.span_singleton_eq_top.mpr hu]; simp
  refine ⟨w,rfl,hP,hP3,hu,?_,?_⟩
  · change 1<σ (447+106*((1+t)/2))
    simp only [map_add,map_one,map_mul,map_ofNat,map_div₀]; linarith
  · have H' := congrArg (algebraMap (𝓞 K) K) H
    change (4+(w:K))^3/(6-w)=(u:K)
    apply (div_eq_iff ?_).mpr
    · rw [mul_comm]; simpa only [map_pow,map_add,map_sub,map_mul,map_ofNat] using H'
    · intro he; change 6-(1+t)/2=0 at he; have hh : t=11 := by linear_combination -2*he
      rw [hh] at ht; norm_num at ht

end MetaMathlibExt
