/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic

/-!
# The residue at one for the quadratic field of discriminant minus twenty

## References

* J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03,
  Chapter VI, Example 2.13(b), p. 191.
-/

namespace NumberField
open scoped NumberField Topology
open Filter InfinitePlace NumberField.Units

private lemma class_two (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {θ : K} (hθ : θ ^ 2 = -5) : Nat.card (ClassGroup (integralClosure ℤ K))=2 := by
  have hm : Squarefree (-5 : ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have hD : discr K = -20 := by
    have h := discr_eq_of_sq_eq (K := K) hK (m := -5) (θ := θ)
      (by exact_mod_cast hθ) hm (by decide)
    norm_num at h; exact h
  obtain ⟨δ,hδ⟩ := exists_sq_eq_discr (K := K) hK
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  let z : ℂ := Complex.I * (Real.sqrt 20 : ℝ)
  have hz : z^2 = -20 := by
    dsimp [z]; rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hh : (σ δ)^2 = z^2 := by
    rw [←map_pow,hδ,hD,hz]; norm_num; exact map_natCast σ 20
  obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.mp hh
  all_goals apply Eq.trans _ (show MetaMathlibExt.gaussClassNumber (-20) = 2 by
    unfold MetaMathlibExt.gaussClassNumber; decide +kernel)
  · apply natCard_classGroup_integralClosure_eq_gaussClassNumber (D := -20) (by decide) σ
      (δ := δ) (by rw [hδ,hD]) (by simpa [z] using e)
    intro x; simpa [hD] using mem_integralClosure_iff_of_sq_eq_discr (K := K) hK hδ x
  · have hneg : (-δ)^2 = discr K := by rwa [neg_sq]
    apply natCard_classGroup_integralClosure_eq_gaussClassNumber (D := -20) (by decide) σ
      (δ := -δ) (by rw [hneg,hD]) (by simp [map_neg,e,z])
    intro x; simpa [hD] using mem_integralClosure_iff_of_sq_eq_discr (K := K) hK hneg x


private lemma torsion_two (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {θ : K} (hθ : θ ^ 2 = -5) : torsionOrder K=2 := by
  classical
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have hf : Squarefree (-5:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have H := congrArg σ hθ
  simp only [map_pow,map_neg,map_ofNat] at H
  have hi := congrArg Complex.im H; have hr := congrArg Complex.re H
  simp only [pow_two, Complex.mul_im, Complex.neg_im, Complex.im_ofNat, neg_zero,
      Complex.mul_re, Complex.neg_re, Complex.re_ofNat] at hi hr
  have re : (σ θ).re=0 := by
    have h : (σ θ).re*(σ θ).im=0 := by linarith
    rcases mul_eq_zero.mp h with a|a
    · exact a
    rw [a] at hr; nlinarith [sq_nonneg (σ θ).re]
  have im : (σ θ).im^2=5 := by rw [re] at hr; nlinarith
  have cases (u : torsion K) : u.val=1 ∨ u.val= -1 := by
    let a : K := u.val.val
    obtain ⟨v,w,hvw⟩ := (mem_integralClosure_iff_of_sq_eq (K := K) hK (m := -5) (θ := θ)
      (by exact_mod_cast hθ) hf (by decide) a).mp u.val.val.2
    have hw : a=v+w*θ := by simpa using hvw
    have hu : ‖σ a‖=1 := by
      apply Complex.norm_eq_one_of_pow_eq_one (n := torsionOrder K) _ (torsionOrder_ne_zero K)
      rw [←map_pow]; change σ (((u.val^(torsionOrder K) : (𝓞 K)ˣ) : 𝓞 K) : K)=1
      rw [pow_torsionOrder_eq_one K u.2]; exact map_one σ
    have hn := Complex.sq_norm (σ a)
    rw [hu,hw,map_add,map_mul] at hn
    simp only [one_pow, map_intCast, Complex.normSq_apply, Complex.add_re,
      Complex.intCast_re, Complex.mul_re, re, mul_zero, Complex.intCast_im, zero_mul,
      sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at hn
    have Z : v^2+5*w^2=1 := by
      exact_mod_cast (show (v:ℝ)^2+5*(w:ℝ)^2=1 by linear_combination -hn-(w:ℝ)^2*im)
    have ww : w=0 := by by_contra h; have : w*w>0 := mul_self_pos.mpr h; nlinarith [sq_nonneg v]
    rw [ww] at hw Z; have hh : v=1 ∨ v= -1 := by
      have : (v-1)*(v+1)=0  := by nlinarith
      rcases mul_eq_zero.mp this with g|g <;> omega
    rcases hh with e|e
    · left; apply Units.ext; apply Subtype.ext; change a=1; simpa [e] using hw
    · right; apply Units.ext; apply Subtype.ext; change a= -1; simpa [e] using hw
  let m (u : torsion K) : Bool := decide (u.val=1)
  have inj : Function.Injective m := by
    intro u v eq; apply Subtype.ext
    change decide (u.val=1) = decide (v.val=1) at eq
    have bic : u.val=1 ↔ v.val=1 := by
      constructor
      · intro h; apply of_decide_eq_true; rw [←eq]; exact decide_eq_true h
      · intro h; apply of_decide_eq_true; rw [eq]; exact decide_eq_true h
    rcases cases u with hu|hu
    · exact hu.trans (bic.mp hu).symm
    · rcases cases v with hv|hv
      · exact (bic.mpr hv).trans hv.symm
      · exact hu.trans hv.symm
  have bound := Nat.card_le_card_of_injective m inj
  change torsionOrder K ≤ Nat.card Bool at bound
  have pos := torsionOrder_pos K; obtain ⟨q,hq⟩ := even_torsionOrder K
  rw [Nat.card_eq_fintype_card,show Fintype.card Bool=2 by decide] at bound; omega

/-- **The Dedekind zeta residue of the quadratic field generated by a square root of minus five.**
Let $K$ be a quadratic number field containing $\theta$ with $\theta^2=-5$. The limit of
$(s-1)\zeta_K(s)$ for real $s$ decreasing to one is $\pi/\sqrt{5}$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, Chapter VI, Example 2.13(b), p. 191, gives the imaginary quadratic residue formula and computes the class number two at discriminant minus twenty. The simplified residue is derived here. -/
public theorem minus_five_dedekind_zeta_residue (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {θ : K} (hθ : θ ^ 2 = -5) :
    Tendsto (fun s : ℝ => (s - 1) * dedekindZeta K s) (𝓝[>] 1)
      (𝓝 ((Real.pi / Real.sqrt 5 : ℝ) : ℂ)) := by
  classical
  have hf : Squarefree (-5:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have D := discr_eq_of_sq_eq (K := K) hK (m := -5) (θ := θ) (by exact_mod_cast hθ) hf (by decide)
  norm_num at D
  have tc : IsTotallyComplex K := ⟨fun w => not_isReal_iff_isComplex.mp (by
    intro h; have e := congrArg (embedding_of_isReal h) hθ
    simp only [map_pow,map_neg,map_ofNat] at e; nlinarith [sq_nonneg (embedding_of_isReal h θ)])⟩
  have r := IsTotallyComplex.nrRealPlaces_eq_zero K
  have c : nrComplexPlaces K=1 := by have := IsTotallyComplex.finrank K; omega
  have hh : classNumber K=2 := by
    rw [classNumber,←Nat.card_eq_fintype_card]; exact class_two K hK hθ
  have places := card_eq_nrRealPlaces_add_nrComplexPlaces K
  have ss : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let w := Classical.arbitrary (InfinitePlace K)
  have empty : IsEmpty {v : InfinitePlace K // v≠w} := ⟨fun v => v.2 (Subsingleton.elim _ _)⟩
  have reg : regulator K=1 := by rw [regulator_eq_det K w ((equivFinRank K).symm)]; simp
  have sqrt : Real.sqrt 20=2*Real.sqrt 5 := by
    rw [show (20:ℝ)=4*5 by norm_num,Real.sqrt_mul (by norm_num)]; norm_num
  have hres : dedekindZeta_residue K=Real.pi / Real.sqrt 5 := by
    rw [dedekindZeta_residue_def,r,c,reg,hh,torsion_two K hK hθ,D]; norm_num [sqrt]; ring
  simpa only [hres] using tendsto_sub_one_mul_dedekindZeta_nhdsGT K

end NumberField
