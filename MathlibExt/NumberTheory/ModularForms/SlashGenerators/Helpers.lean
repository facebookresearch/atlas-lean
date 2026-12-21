/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ForMathlib/ModularFormsHelpers.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.SlashGenerators`; adapted the proofs to the current Mathlib API.
-/

module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# Modular-form helpers (candidates for mathlib upstreaming)

Collected small lemmas about:
* `UpperHalfPlane.atImInfty` (filter of large imaginary part)
* `ModularGroup.S` action on `ℍ`
* Slash actions by `-1` / negated matrices in even weight
-/

namespace MathlibExt.SlashGenerators

@[expose] public section

open UpperHalfPlane ModularForm Filter ModularGroup
open scoped MatrixGroups

/-- Unfold `∀ᶠ z in UpperHalfPlane.atImInfty, p z` into an explicit bound on the imaginary part. -/
public lemma eventually_atImInfty {p : UpperHalfPlane → Prop} :
    (∀ᶠ x in UpperHalfPlane.atImInfty, p x) ↔
      ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im → p z :=
  UpperHalfPlane.atImInfty_mem {x | p x}

/-- The imaginary-part map `z ↦ z.im` tends to `∞` along the filter `UpperHalfPlane.atImInfty`. -/
public lemma tendsto_im_atImInfty :
    Tendsto (fun x : UpperHalfPlane ↦ x.im) UpperHalfPlane.atImInfty atTop := by
  simp [UpperHalfPlane.atImInfty, Filter.tendsto_iff_comap]

/-- Coercion of the `S`-action on `ℍ`: `(S • z : ℂ) = -1 / z`. -/
public theorem coe_S_smul (z : UpperHalfPlane) :
    (↑(S • z) : ℂ) = (-1 : ℂ) / (z : ℂ) := by
  simpa [div_eq_mul_inv] using congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul (z := z))

/-- Explicit matrix for `S * T` in `SL(2, ℤ)`. -/
public theorem S_mul_T :
    S * T = ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S, T]

/-- Coercion of the `(S * T)`-action on `ℍ`: `((S * T) • z : ℂ) = -1 / (z + 1)`. -/
public theorem coe_ST_smul (z : UpperHalfPlane) :
    (↑((S * T) • z) : ℂ) = (-1 : ℂ) / ((z : ℂ) + 1) := by
  simpa [S_mul_T] using coe_specialLinearGroup_apply (g := S * T) (z := z)

/-- Negating a matrix does not change the slash action for even weight (`SL(2, ℤ)` version). -/
@[simp] public theorem slash_neg' {k : ℤ} (g : SL(2, ℤ)) (f : ℍ → ℂ) (hk : Even k) :
    f ∣[k] (-g) = f ∣[k] g := by
  rw [SL_slash, SL_slash, show ((-g : SL(2, ℤ)) : GL (Fin 2) ℝ) = -(g : GL (Fin 2) ℝ) by
    ext; simp, slash_neg, hk.neg_one_zpow, one_mul]

end
end MathlibExt.SlashGenerators
