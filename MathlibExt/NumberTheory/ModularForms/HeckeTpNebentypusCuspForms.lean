/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import MathlibExt.NumberTheory.ModularForms.HeckeTypeStableCoefficients

/-!
# The Hecke operator `T_p` on cusp forms with character

For a Dirichlet character `ε` modulo `N`, a prime `p ∤ N` and a cusp form `g` of weight `k` on
`Γ₁(N)` with character `ε` (`CuspForm.HasNebentypus`), the cusp form `T_p g` (`CuspForm.heckeT`)
again has character `ε`, and its `q`-coefficients are `a_{pn}(g) + ε(p) p^{k-1} a_{n/p}(g)`
(`CuspForm.hasNebentypus_heckeT_and_qCoeff`; its two parts separately, in the argument order of
their modular-form counterparts: `CuspForm.HasNebentypus.heckeT` and
`CuspForm.qCoeff_heckeT_of_hasNebentypus`). On cusp forms, `CuspForm.heckeT` is the Hecke operator
`ModularForm.heckeTGamma1` on modular forms (`CuspForm.toModularFormₗ_heckeT`).
-/

@[expose] public section

open CongruenceSubgroup UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups ModularForm

namespace CuspForm

variable {N p : ℕ} {k : ℤ}

-- On cusp forms on `Γ₁(N)`, `T_p` (`CuspForm.heckeT`) is the Hecke operator `heckeTGamma1` on
-- modular forms, for `p` prime not dividing `N`: both are the sum of `g ∣[k] a` over main's coset
-- representatives `heckeCosetRepsGamma1 p σ`.
theorem toModularFormₗ_heckeT [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (g : CuspForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k) :
    toModularFormₗ (heckeT N le_rfl p hp.ne_zero g) =
      ModularForm.heckeTGamma1 hp (toModularFormₗ g) := by
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : SL(2, ℤ), σ ∈ Gamma0 N ∧ ((σ 1 1 : ℤ) : ZMod N) = p :=
    ⟨_, (gammaLift N (unitOfPrimeNotDvd hp hpN)).2, gammaLift_apply_11 hp hpN⟩
  ext τ
  change (heckeT N le_rfl p hp.ne_zero g) τ = (ModularForm.heckeTGamma1 hp (toModularFormₗ g)) τ
  rw [(coe_heckeT_Gamma1_eq_sum hp hpN g).2 σ hσ hσp, ModularForm.heckeTGamma1,
    ModularForm.coe_doubleCosetMap_eq_sum _ _ _
      ((doubleCoset_diag_Gamma1_eq hp hpN).trans (image_heckeSetGamma1_eq_iUnion hp hpN hσ hσp))
      (fun a ha a' ha' h => heckeCosetRepsGamma1_disjoint hp ha ha' h)]
  rfl

/-- **The Hecke operator `T_p` on cusp forms with character.** Let `N ≥ 1`, let `ε` be a Dirichlet
character modulo `N`, let `p` be a prime not dividing `N`, and let `g = ∑ aₙ qⁿ` be a cusp form of
weight `k` on `Γ₁(N)` with character `ε`, that is `g ∣[k] γ = ε(d) g` for every
`γ = (a b; c d) ∈ Γ₀(N)` (`CuspForm.HasNebentypus`). Then the cusp form `T_p g`
(`CuspForm.heckeT`) again has character `ε`, and
$$T_p g = \sum_n a_{pn} q^n + \varepsilon(p)\, p^{k-1} \sum_n a_n q^{pn},$$
that is, its `n`-th `q`-coefficient is `a_{pn} + ε(p) p^{k-1} a_{n/p}`, the last term only when
`p ∣ n`.

On cusp forms, `T_p` is the Hecke operator `ModularForm.heckeTGamma1` on modular forms
(`CuspForm.toModularFormₗ_heckeT`), which preserves the character
(`ModularForm.HasNebentypus.heckeTGamma1`) and acts on `q`-coefficients by this formula
(`ModularForm.qCoeff_heckeTGamma1`).

Source: K. Ribet and W. Stein, *Lectures on Modular Forms and Hecke Operators* (2017), §8.2.1,
pp. 66–67 ($\Gamma_1(N)$ is normal in $\Gamma_0(N)$; the space $S_k(\Gamma_1(N), \varepsilon)$),
and §8.2.2, p. 68 (the operator $T_p$ on $S_k(\Gamma_1(N), \varepsilon)$ and its effect on
$q$-expansions); that $T_p$ preserves $S_k(\Gamma_1(N), \varepsilon)$ is used there without proof,
and is derived here from the corresponding facts for modular forms. -/
theorem hasNebentypus_heckeT_and_qCoeff [NeZero N] {ε : DirichletCharacter ℂ N}
    {g : CuspForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k} (hg : g.HasNebentypus ε)
    (hp : p.Prime) (hpN : ¬ p ∣ N) :
    (heckeT N le_rfl p hp.ne_zero g).HasNebentypus ε ∧ ∀ n : ℕ,
      ModularFormClass.qCoeff ⇑(heckeT N le_rfl p hp.ne_zero g) n =
        ModularFormClass.qCoeff ⇑g (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
          (if p ∣ n then ModularFormClass.qCoeff ⇑g (n / p) else 0) := by
  have hg' : ModularForm.HasNebentypus ε (toModularFormₗ g) := hg
  have h := toModularFormₗ_heckeT hp hpN g
  refine ⟨?_, fun n => ?_⟩
  · have := hg'.heckeTGamma1 hp hpN
    rw [← h] at this
    exact this
  · have := ModularForm.qCoeff_heckeTGamma1 hp hpN hg' n
    rw [← h] at this
    exact this

-- `T_p` preserves the character `ε`, for a prime `p ∤ N`: the first part of
-- `hasNebentypus_heckeT_and_qCoeff`, in the argument order of
-- `ModularForm.HasNebentypus.heckeTGamma1`.
theorem HasNebentypus.heckeT [NeZero N] {ε : DirichletCharacter ℂ N}
    {g : CuspForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (hg : g.HasNebentypus ε) : (CuspForm.heckeT N le_rfl p hp.ne_zero g).HasNebentypus ε :=
  (hasNebentypus_heckeT_and_qCoeff hg hp hpN).1

-- The `q`-coefficients of `T_p g`, for a prime `p ∤ N` and `g` with character `ε`: the second part
-- of `hasNebentypus_heckeT_and_qCoeff`, in the argument order of `ModularForm.qCoeff_heckeTGamma1`.
theorem qCoeff_heckeT_of_hasNebentypus [NeZero N] {ε : DirichletCharacter ℂ N}
    {g : CuspForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (hg : g.HasNebentypus ε) (n : ℕ) :
    ModularFormClass.qCoeff ⇑(heckeT N le_rfl p hp.ne_zero g) n =
      ModularFormClass.qCoeff ⇑g (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
        (if p ∣ n then ModularFormClass.qCoeff ⇑g (n / p) else 0) :=
  (hasNebentypus_heckeT_and_qCoeff hg hp hpN).2 n

end CuspForm
