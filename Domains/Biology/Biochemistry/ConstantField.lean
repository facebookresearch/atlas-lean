/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.HodgkinHuxley
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-field boundary values

`WantedExt.Biology.ConstantFieldWanted.IsSlabSolution` describes the constant-field
boundary-value problem with derivatives within the closed slab.

## Main results

`WantedExt.Biology.ConstantFieldWanted.constant_field_boundary_value` proves continuity,
positivity and reflection of the Bernoulli factor, determines the flux for positive slab width
and diffusion coefficient, and gives existence and uniqueness on the slab. The proof compares
solutions with affine profiles at zero field and exponential profiles at nonzero field.

Source: generalising O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field
equation' in membrane ion transport", Journal of General Physiology 149(10) (2017), 911–920,
https://doi.org/10.1085/jgp.201711839, Appendix A, equations (A2)–(A8), which derive the flux
formula for nonzero reduced voltage, and "The Goldman current equation", equations
(13a)–(14), which combine the cation and anion currents.
-/

@[expose] public section

namespace WantedExt.Biology.ConstantFieldWanted

open MathlibExt.Biology.Biophysics.HodgkinHuxley (vtrap)

/-- `IsSlabSolution a D w c₀ cₐ J c` holds when `c : ℝ → ℝ` is continuously differentiable
on `[0, a]`, satisfies `c'(x) - (w / a) c(x) = -J / D` at every `x ∈ [0, a]`, where `c'`
is the derivative of `c` within `[0, a]`, and has `c 0 = c₀` and `c a = cₐ`. -/
def IsSlabSolution (a D w c₀ cₐ J : ℝ) (c : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 c (Set.Icc 0 a) ∧
    (∀ x ∈ Set.Icc 0 a,
      derivWithin c (Set.Icc 0 a) x - (w / a) * c x = -J / D) ∧
    c 0 = c₀ ∧ c a = cₐ

private theorem ode_eq (a k b : ℝ) (ha : 0 < a) (f g : ℝ → ℝ)
    (hf : DifferentiableOn ℝ f (Set.Icc 0 a))
    (hg : DifferentiableOn ℝ g (Set.Icc 0 a))
    (hf' : ∀ x ∈ Set.Icc 0 a, derivWithin f (Set.Icc 0 a) x - k * f x = -b)
    (hg' : ∀ x ∈ Set.Icc 0 a, derivWithin g (Set.Icc 0 a) x - k * g x = -b)
    (h0 : f 0 = g 0) : Set.EqOn f g (Set.Icc 0 a) := by
  let q := fun x => (f x - g x) * Real.exp (-k * x)
  have he (x : ℝ) : HasDerivAt (fun y => Real.exp (-k * y))
      (Real.exp (-k * x) * -k) x :=
    by
      simpa only [Function.comp_def, mul_one, id_eq] using (Real.hasDerivAt_exp (-k * x)).comp x
        ((hasDerivAt_id x).const_mul (-k))
  have hq (x : ℝ) (hx : x ∈ Set.Icc 0 a) : HasDerivWithinAt q 0 (Set.Icc 0 a) x := by
    convert ((hf x hx).hasDerivWithinAt.sub (hg x hx).hasDerivWithinAt).mul
      (he x).hasDerivWithinAt using 1
    have h := hf' x hx
    have h' := hg' x hx
    dsimp
    have hd : derivWithin f (Set.Icc 0 a) x - derivWithin g (Set.Icc 0 a) x =
        k * (f x - g x) := by linarith
    rw [hd]
    ring
  have hconst : ∀ x ∈ Set.Icc 0 a, q x = (fun _ : ℝ => 0) x :=
    eq_of_derivWithin_eq (fun x hx => (hq x hx).differentiableWithinAt)
      (differentiableOn_const 0)
      (fun x hx => by
        rw [(hq x (Set.mem_Icc_of_Ico hx)).derivWithin
          (uniqueDiffOn_Icc ha x (Set.mem_Icc_of_Ico hx))]
        simp)
      (by simp [q, h0])
  intro x hx
  have h := hconst x hx
  dsimp [q] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _))

private theorem affine_profile (b c₀ : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ => c₀ - b * x) ∧
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => c₀ - b * y) (-b) x) := by
  refine ⟨contDiff_const.sub (contDiff_const.mul contDiff_id), ?_⟩
  intro x
  simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul b).const_sub c₀

private theorem exponential_profile (k b c₀ : ℝ) (hk : k ≠ 0) :
    ContDiff ℝ 1 (fun x : ℝ => (c₀ - b / k) * Real.exp (k * x) + b / k) ∧
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => (c₀ - b / k) * Real.exp (k * y) + b / k)
      (k * ((c₀ - b / k) * Real.exp (k * x) + b / k) - b) x) := by
  refine ⟨(contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id))).add contDiff_const, ?_⟩
  intro x
  have he : HasDerivAt (fun y : ℝ => Real.exp (k * y)) (Real.exp (k * x) * k) x := by
    simpa only [Function.comp_def, mul_one, id_eq] using
      (Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id x).const_mul k)
  convert (he.const_mul (c₀ - b / k)).add_const (b / k) using 1
  field_simp
  ring

private theorem slab_of_global (a D w c₀ cₐ J : ℝ) (ha : 0 < a) (p : ℝ → ℝ)
    (hp : ContDiff ℝ 1 p)
    (hp' : ∀ x : ℝ, HasDerivAt p ((w / a) * p x - J / D) x)
    (h0 : p 0 = c₀) (hpa : p a = cₐ) : IsSlabSolution a D w c₀ cₐ J p := by
  refine ⟨hp.contDiffOn, ?_, h0, hpa⟩
  intro x hx
  rw [(hp' x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha x hx)]
  ring

private theorem slab_compare (a D w c₀ cₐ J : ℝ) (ha : 0 < a) (c p : ℝ → ℝ)
    (hc : IsSlabSolution a D w c₀ cₐ J c) (hp : ContDiff ℝ 1 p)
    (hp' : ∀ x : ℝ, HasDerivAt p ((w / a) * p x - J / D) x)
    (h0 : p 0 = c₀) : Set.EqOn c p (Set.Icc 0 a) := by
  apply ode_eq a (w / a) (J / D) ha c p
    (hc.1.differentiableOn (by decide))
    (hp.differentiable (by decide)).differentiableOn
    (fun x hx => by simpa only [neg_div] using hc.2.1 x hx)
  · intro x hx
    rw [(hp' x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha x hx)]
    ring
  · exact hc.2.2.1.trans h0.symm

private theorem profile_exists (a D w c₀ cₐ J : ℝ) (ha : 0 < a) (hD : 0 < D) :
    ∃ p : ℝ → ℝ, ContDiff ℝ 1 p ∧
      (∀ x : ℝ, HasDerivAt p ((w / a) * p x - J / D) x) ∧
      p 0 = c₀ ∧
      (p a = cₐ ↔ J = (D / a) * vtrap w * (c₀ * Real.exp w - cₐ)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hD0 : D ≠ 0 := hD.ne'
  by_cases hw : w = 0
  · subst w
    refine ⟨fun x => c₀ - (J / D) * x, (affine_profile (J / D) c₀).1, ?_, ?_, ?_⟩
    · intro x
      simpa using (affine_profile (J / D) c₀).2 x
    · simp
    · simp only [vtrap, ↓reduceIte, Real.exp_zero, mul_one]
      constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith
  · have hk : w / a ≠ 0 := div_ne_zero hw ha0
    have he : Real.exp w - 1 ≠ 0 := by
      intro h
      apply hw
      exact Real.exp_injective (by simpa only [Real.exp_zero] using sub_eq_zero.mp h)
    refine ⟨fun x => (c₀ - (J / D) / (w / a)) * Real.exp ((w / a) * x) +
      (J / D) / (w / a), (exponential_profile (w / a) (J / D) c₀ hk).1,
      (exponential_profile (w / a) (J / D) c₀ hk).2, ?_, ?_⟩
    · simp
    · dsimp only
      rw [div_mul_cancel₀ w ha0, MathlibExt.Biology.Biophysics.HodgkinHuxley.vtrap_of_ne hw]
      constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith

private theorem vtrap_reflection (w : ℝ) : vtrap (-w) = Real.exp w * vtrap w := by
  by_cases hw : w = 0
  · subst w
    simp [vtrap]
  · have he : Real.exp w - 1 ≠ 0 := by
      intro h
      apply hw
      exact Real.exp_injective (by simpa only [Real.exp_zero] using sub_eq_zero.mp h)
    rw [MathlibExt.Biology.Biophysics.HodgkinHuxley.vtrap_of_ne (neg_ne_zero.mpr hw),
      MathlibExt.Biology.Biophysics.HodgkinHuxley.vtrap_of_ne hw, Real.exp_neg]
    field_simp [show 1 - Real.exp w ≠ 0 from
      sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp he))]
    ring

/-- The Bernoulli factor `ψ(w) = w / (exp(w) - 1)` for `w ≠ 0`, `ψ(0) = 1`, is continuous
and strictly positive, and for all real `w, c₀, cₐ` it satisfies `ψ(-w) = exp(w) ψ(w)` and
`-ψ(-w) (c₀ exp(-w) - cₐ) = ψ(w) (cₐ exp(w) - c₀)`. Here `ψ` is the existing function
`MathlibExt.Biology.Biophysics.HodgkinHuxley.vtrap`. For positive slab width `a` and diffusion
coefficient `D`, every `C¹` solution of `c' - (w/a)c = -J/D` with endpoints `c₀, cₐ` has flux
`J = (D/a) ψ(w) (c₀ exp(w) - cₐ)`, and this flux admits a solution unique on `[0, a]`.
The field `w` and both endpoint values are arbitrary reals, including zero field. Profiles
are represented by real functions; endpoint derivatives are within `[0, a]`, and uniqueness
asserts equality only on that slab.

Source: generalising O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field
equation' in membrane ion transport", Journal of General Physiology 149(10) (2017), 911–920,
https://doi.org/10.1085/jgp.201711839, Appendix A, equations (A2)–(A8), which derive the flux
formula for nonzero reduced voltage, and "The Goldman current equation", equations
(13a)–(14), which combine the cation and anion currents. -/
public theorem constant_field_boundary_value :
    Continuous vtrap ∧
    (∀ w : ℝ, 0 < vtrap w) ∧
    (∀ w : ℝ, vtrap (-w) = Real.exp w * vtrap w) ∧
    (∀ w c₀ cₐ : ℝ,
      -vtrap (-w) * (c₀ * Real.exp (-w) - cₐ) =
        vtrap w * (cₐ * Real.exp w - c₀)) ∧
    (∀ a D w c₀ cₐ : ℝ, 0 < a → 0 < D →
      (∀ (c : ℝ → ℝ) (J : ℝ), IsSlabSolution a D w c₀ cₐ J c →
        J = (D / a) * vtrap w * (c₀ * Real.exp w - cₐ)) ∧
      (∃ c : ℝ → ℝ,
        IsSlabSolution a D w c₀ cₐ
          ((D / a) * vtrap w * (c₀ * Real.exp w - cₐ)) c ∧
        ∀ c' : ℝ → ℝ,
          IsSlabSolution a D w c₀ cₐ
            ((D / a) * vtrap w * (c₀ * Real.exp w - cₐ)) c' →
          Set.EqOn c' c (Set.Icc 0 a)))
    := by
  refine ⟨MathlibExt.Biology.Biophysics.HodgkinHuxley.contDiff_vtrap.continuous,
    MathlibExt.Biology.Biophysics.HodgkinHuxley.vtrap_pos, vtrap_reflection, ?_, ?_⟩
  · intro w c₀ cₐ
    rw [vtrap_reflection, Real.exp_neg]
    field_simp
    ring
  · intro a D w c₀ cₐ ha hD
    constructor
    · intro c J hc
      obtain ⟨p, hp, hp', hp0, hpa⟩ := profile_exists a D w c₀ cₐ J ha hD
      have heq := slab_compare a D w c₀ cₐ J ha c p hc hp hp' hp0
      exact hpa.mp ((heq ⟨ha.le, le_rfl⟩).symm.trans hc.2.2.2)
    · obtain ⟨p, hp, hp', hp0, hpa⟩ :=
        profile_exists a D w c₀ cₐ ((D / a) * vtrap w * (c₀ * Real.exp w - cₐ)) ha hD
      refine ⟨p, slab_of_global a D w c₀ cₐ _ ha p hp hp' hp0 (hpa.mpr rfl), ?_⟩
      intro c hc
      exact slab_compare a D w c₀ cₐ _ ha c p hc hp hp' hp0

end WantedExt.Biology.ConstantFieldWanted
