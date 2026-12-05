/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightTwoCharacters

#check @ModularForm.ofSlashInvariant
#check @ModularForm.coe_ofSlashInvariant
#check @ModularForm.rescaleGamma1
#check @ModularForm.coe_rescaleGamma1_apply
#check @ModularForm.rescaleGamma1_apply
#check @ModularForm.HasNebentypus.rescaleGamma1
#check @ModularForm.qCoeff_rescaleGamma1
#check @EisensteinSeries.eisensteinTwoCharacter
#check @EisensteinSeries.hasNebentypus_eisensteinTwoCharacter
#check @EisensteinSeries.qCoeff_eisensteinTwoCharacter
#check @EisensteinSeries.qExpansion_eisensteinTwoCharacter
#check @EisensteinSeries.eisensteinTwoTrivial
#check @EisensteinSeries.hasNebentypus_eisensteinTwoTrivial
#check @EisensteinSeries.qCoeff_eisensteinTwoTrivial
#check @EisensteinSeries.qExpansion_eisensteinTwoTrivial

open CongruenceSubgroup EisensteinSeries ModularForm
open scoped MatrixGroups ModularForm

/-! ### Change of group -/

-- A form for `Γ(2)` invariant under `Γ₀(2)` is a form for `Γ₀(2)` with the same values.
example {k : ℤ} (f : ModularForm Γ(2) k) (hf : ∀ γ ∈ Gamma0 2, ⇑f ∣[k] γ = ⇑f)
    (τ : UpperHalfPlane) :
    let g : ModularForm (Gamma0 2) k := ModularForm.ofSlashInvariant f hf
    g τ = f τ := by
  intro g
  exact congrFun (ModularForm.coe_ofSlashInvariant f hf) τ

/-! ### Rescaling -/

-- Rescaling by `1` does not change the values.
example {R M : ℕ} [NeZero M] (h : 1 * R ∣ M) {k : ℤ} (f : ModularForm (Gamma1 R) k)
    (τ : UpperHalfPlane) : rescaleGamma1 h k f τ = f τ := by
  rw [rescaleGamma1_apply, heckeDiagMatrix_one, one_smul, Nat.cast_one, one_zpow, one_mul]

-- The `q`-coefficients of a rescaled form vanish off the multiples of `d` ...
example {R M d : ℕ} [NeZero M] (h : d * R ∣ M) {k : ℤ} (f : ModularForm (Gamma1 R) k) {n : ℕ}
    (hn : ¬ d ∣ n) : ModularFormClass.qCoeff (rescaleGamma1 h k f) n = 0 := by
  rw [qCoeff_rescaleGamma1, ite_eq_right hn]

-- ... and are `d ^ (k - 1)` times those of `f` at the multiples of `d`.
example {R M d : ℕ} [NeZero M] (h : d * R ∣ M) {k : ℤ} (f : ModularForm (Gamma1 R) k) (m : ℕ) :
    ModularFormClass.qCoeff (rescaleGamma1 h k f) (d * m) =
      (d : ℂ) ^ (k - 1) * ModularFormClass.qCoeff f m := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne M) (dvd_of_mul_right_dvd h)
  rw [qCoeff_rescaleGamma1, ite_eq_left (dvd_mul_right d m),
    Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd)]

-- A form with trivial nebentypus keeps it after rescaling.
example {R M d : ℕ} [NeZero M] (h : d * R ∣ M) {k : ℤ} {f : ModularForm (Gamma1 R) k}
    (hf : HasNebentypus (1 : DirichletCharacter ℂ R) f) :
    HasNebentypus (1 : DirichletCharacter ℂ M) (rescaleGamma1 h k f) := by
  simpa [DirichletCharacter.changeLevel_one] using hf.rescaleGamma1 h

/-! ### The forms `E₂^{ψ,φ,t}` -/

-- Every `E₂^{ψ,φ,t}` lies in the space of forms of type `(2, χ)`.
example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (T : CharacterTriple N χ) :
    eisensteinTwoCharacter T ∈ typeSubmodule N 2 χ :=
  hasNebentypus_eisensteinTwoCharacter T

-- For an odd character, `E₂^{ψ,φ,t}` is zero.
example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (T : CharacterTriple N χ)
    (hχ : χ (-1) = -1) : eisensteinTwoCharacter T = 0 :=
  (hasNebentypus_eisensteinTwoCharacter T).eq_zero_of_ne (by rw [hχ]; norm_num)

-- For the remaining character-coefficient examples, assume `χ (-1) = 1` and `(u, v) ≠ (1, 1)`.

-- For `t = 1`, the coefficient of `q` is `1`.
example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (T : CharacterTriple N χ)
    (hχ : χ (-1) = 1) (hT : ¬ (T.u = 1 ∧ T.v = 1)) (ht : T.t = 1) :
    ModularFormClass.qCoeff (eisensteinTwoCharacter T) 1 = 1 := by
  rw [qCoeff_eisensteinTwoCharacter T hχ hT one_ne_zero, ht, ite_eq_left (one_dvd 1),
    Nat.div_one]
  exact (isEigensystem_sigmaChar 1 T.ψ T.φ).1

-- For `t = 1` and a prime `p`, the coefficient of `q ^ p` is `ψ(p) + φ(p) p`.
example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (T : CharacterTriple N χ)
    (hχ : χ (-1) = 1) (hT : ¬ (T.u = 1 ∧ T.v = 1)) (ht : T.t = 1) {p : ℕ} (hp : p.Prime) :
    ModularFormClass.qCoeff (eisensteinTwoCharacter T) p =
      T.ψ (p : ZMod T.u) + T.φ (p : ZMod T.v) * p := by
  rw [qCoeff_eisensteinTwoCharacter T hχ hT hp.ne_zero, ht, ite_eq_left (one_dvd p),
    Nat.div_one, sigmaChar_prime 1 T.ψ T.φ hp, pow_one]

-- For `t = 2`, the coefficient of `q ^ 3` is `0` ...
example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (T : CharacterTriple N χ)
    (hχ : χ (-1) = 1) (hT : ¬ (T.u = 1 ∧ T.v = 1)) (ht : T.t = 2) :
    ModularFormClass.qCoeff (eisensteinTwoCharacter T) 3 = 0 := by
  rw [qCoeff_eisensteinTwoCharacter T hχ hT (by norm_num), ht, ite_eq_right (by norm_num)]

-- ... and the coefficient of `q ^ 2` is `σ₁^{ψ,φ}(1) = 1`.
example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (T : CharacterTriple N χ)
    (hχ : χ (-1) = 1) (hT : ¬ (T.u = 1 ∧ T.v = 1)) (ht : T.t = 2) :
    ModularFormClass.qCoeff (eisensteinTwoCharacter T) 2 = 1 := by
  rw [qCoeff_eisensteinTwoCharacter T hχ hT (by norm_num), ht, ite_eq_left (dvd_refl 2),
    Nat.div_self two_pos]
  exact (isEigensystem_sigmaChar 1 T.ψ T.φ).1

-- The coefficients of positive index of the `q`-expansion are those of the expanded series.
example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (T : CharacterTriple N χ)
    (hχ : χ (-1) = 1) (hT : ¬ (T.u = 1 ∧ T.v = 1)) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (eisensteinTwoCharacter T)) =
      PowerSeries.coeff n
        (PowerSeries.expand T.t T.t_ne_zero (PowerSeries.mk (sigmaChar 1 T.ψ T.φ))) := by
  rw [qExpansion_eisensteinTwoCharacter T hχ hT, map_add, PowerSeries.coeff_C,
    ite_eq_right hn, zero_add]

/-! ### The forms with trivial character -/

private lemma sigma_one_two : ArithmeticFunction.sigma 1 2 = 3 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

private lemma sigma_one_three : ArithmeticFunction.sigma 1 3 = 4 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

private lemma sigma_one_four : ArithmeticFunction.sigma 1 4 = 7 := by
  rw [ArithmeticFunction.sigma_one_apply]
  decide

-- The form has trivial nebentypus.
example (N : ℕ) [NeZero N] {t : ℕ} (ht : t ∣ N) :
    eisensteinTwoTrivial N ht ∈ typeSubmodule N 2 1 :=
  hasNebentypus_eisensteinTwoTrivial N ht

-- `t = 2`: the coefficient of `q` is `σ₁(1) = 1` (`2 ∤ 1`).
example : ModularFormClass.qCoeff (eisensteinTwoTrivial 2 (dvd_refl 2)) 1 = 1 := by
  rw [qCoeff_eisensteinTwoTrivial 2 (dvd_refl 2) one_ne_zero, ite_eq_right (by norm_num)]
  simp

-- `t = 2`: the coefficient of `q ^ 2` is `σ₁(2) - 2 σ₁(1) = 1`.
example : ModularFormClass.qCoeff (eisensteinTwoTrivial 2 (dvd_refl 2)) 2 = 1 := by
  rw [qCoeff_eisensteinTwoTrivial 2 (dvd_refl 2) two_ne_zero, ite_eq_left (dvd_refl 2),
    Nat.div_self two_pos, sigma_one_two]
  norm_num

-- `t = 2`: the coefficient of `q ^ 3` is `σ₁(3) = 4`.
example : ModularFormClass.qCoeff (eisensteinTwoTrivial 2 (dvd_refl 2)) 3 = 4 := by
  rw [qCoeff_eisensteinTwoTrivial 2 (dvd_refl 2) (by norm_num), ite_eq_right (by norm_num),
    sigma_one_three]
  norm_num

-- `t = 2`: the coefficient of `q ^ 4` is `σ₁(4) - 2 σ₁(2) = 1`.
example : ModularFormClass.qCoeff (eisensteinTwoTrivial 2 (dvd_refl 2)) 4 = 1 := by
  rw [qCoeff_eisensteinTwoTrivial 2 (dvd_refl 2) (by norm_num), ite_eq_left (by norm_num),
    show 4 / 2 = 2 by norm_num, sigma_one_four, sigma_one_two]
  norm_num

-- `t = 1`: every coefficient of positive index is `0`.
example (N : ℕ) [NeZero N] {n : ℕ} (hn : n ≠ 0) :
    ModularFormClass.qCoeff (eisensteinTwoTrivial N (one_dvd N)) n = 0 := by
  rw [qCoeff_eisensteinTwoTrivial N (one_dvd N) hn, ite_eq_left (one_dvd n), Nat.div_one]
  simp

-- The coefficients of positive index of the `q`-expansion, through the power series.
example (N : ℕ) [NeZero N] {t : ℕ} (ht : t ∣ N) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (eisensteinTwoTrivial N ht)) =
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) -
        (t : ℂ) * (if t ∣ n then ((ArithmeticFunction.sigma 1 (n / t) : ℕ) : ℂ) else 0) := by
  rw [← ModularFormClass.qCoeff_eq, qCoeff_eisensteinTwoTrivial N ht hn]
