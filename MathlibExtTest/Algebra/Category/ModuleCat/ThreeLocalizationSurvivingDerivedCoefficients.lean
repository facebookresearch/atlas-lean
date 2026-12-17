/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeLocalizationDerivedCoefficients

/-!
# A nonflat coefficient surviving localization at three

Set $C=\mathrm{Mod}_{\mathbb Z}$, $F=1_C$, $S=\{3^k:k\ge0\}$,
$A=S^{-1}\mathbb Z$, $G:C\to\mathrm{Mod}_A$ the localization functor,
$T=\mathbb Z/2\mathbb Z$, and $α_j=j1_F$ for $j=2,3$.
Every denominator fixes $1\in T$, so its localized image is nonzero.
The nonflat module $T$ survives; $G(\mathrm R^0F(T))$ is nonzero, with
invertible scalar three and zero scalar two. The family $α_2$ is nonzero.

**Hypotheses.** The fixed integer-module data above.

**Source.** The localization annihilator criterion, flat-module regularity,
and the degree-zero comparison for the identity functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.ThreeLocalizationDerivedCoefficients (S A C G F α)

namespace MathlibExtTest.ThreeLocalizationSurvivingDerivedCoefficients

/-- **Two-torsion coefficient.** Set $T=\mathbb Z/2\mathbb Z$ in
$C=\mathrm{Mod}_{\mathbb Z}$.

**Hypotheses.** The standard integer action on $T$.

**Source.** A quotient ring as an integer module. -/
abbrev torsionTwo : C := ModuleCat.of ℤ (ZMod 2)

/-- **Scalar-two family.** Set $α_2=2\,1_F:F\to F$ for
$F=1_{\mathrm{Mod}_{\mathbb Z}}$.

**Hypotheses.** The additive integer-module functor category.

**Source.** Scalar multiplication of natural transformations. -/
abbrev α₂ : F ⟶ F := (2 : ℕ) • 𝟙 F

/-- **Denominators fix one.** For $S=\{3^k:k\ge0\}$ and
$T=\mathbb Z/2\mathbb Z$, every $s\in S$ satisfies $s\cdot1=1$ in $T$.

**Hypotheses.** Every nonnegative exponent, including zero.

**Source.** $3\cdot1=1$ in $T$ and induction on powers. -/
theorem denominator_smul_one (s : S) :
    (s : ℤ) • (1 : ZMod 2) = 1 := by
  obtain ⟨k, hk⟩ := s.property
  rw [← hk]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_smul,
        show (3 : ℤ) • (1 : ZMod 2) = 1 by decide, ih]

/-- **Nonzero localized element.** If $T=\mathbb Z/2\mathbb Z$,
$S=\{3^k:k\ge0\}$, and $j_T:T\to S^{-1}T$ is localization,
then $j_T(1)\ne0$.

**Hypotheses.** Localization of the integer module $T$.

**Source.** The annihilator criterion; no denominator kills $1$. -/
theorem localized_one_ne_zero :
    torsionTwo.localizedModuleMkLinearMap S (1 : ZMod 2) ≠ 0 := by
  intro h
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff S (torsionTwo.localizedModuleMkLinearMap S)).mp h
  change (s : ℤ) • (1 : ZMod 2) = 0 at hs
  exact (by decide : (1 : ZMod 2) ≠ 0)
    ((denominator_smul_one s).symm.trans hs)

/-- **The coefficient survives.** For $T=\mathbb Z/2\mathbb Z$,
$S=\{3^k:k\ge0\}$, $A=S^{-1}\mathbb Z$, and localization
$G:\mathrm{Mod}_{\mathbb Z}\to\mathrm{Mod}_A$, one has $G(T)\ne0$.

**Hypotheses.** These fixed module and localization data.

**Source.** The nonzero localized image of $1$. -/
theorem localized_torsionTwo_not_isZero : ¬ IsZero (G.obj torsionTwo) := by
  intro h
  have hs := (ModuleCat.isZero_iff_subsingleton).mp h
  exact localized_one_ne_zero (hs.elim _ _)

/-- **Nonflatness.** The integer module $T=\mathbb Z/2\mathbb Z$ is
not flat over $\mathbb Z$.

**Hypotheses.** The standard module structure.

**Source.** Flatness preserves regular multiplication by $2$, which kills
the nonzero element $1\in T$. -/
theorem torsionTwo_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  letI := h
  have hr : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular
      (.of_ne_zero (by decide : (2 : ℤ) ≠ 0))
  exact (by decide : (1 : ZMod 2) ≠ 0) (hr (by decide))

/-- **Nonzero coefficient family.** For $F=1_{\mathrm{Mod}_{\mathbb Z}}$
and $α_2=2\,1_F$, one has $α_2\ne0$.

**Hypotheses.** The identity functor on integer modules.

**Source.** Its free-module component sends $1$ to $2\ne0$. -/
theorem scalar_two_coefficient_ne_zero : α₂ ≠ 0 := by
  intro h
  have hh := congrArg
    (fun τ : F ⟶ F => (τ.app (ModuleCat.of ℤ ℤ)).hom (1 : ℤ)) h
  change (2 : ℤ) = 0 at hh
  exact (by decide : (2 : ℤ) ≠ 0) hh

/-- **Scalar two on torsion.** For $T=\mathbb Z/2\mathbb Z$,
$F=1_{\mathrm{Mod}_{\mathbb Z}}$, $α_2=2\,1_F$, one has $(α_2)_T=0$.

**Hypotheses.** These fixed coefficient data.

**Source.** Multiplication by $2$ is zero in $T$. -/
theorem torsionTwo_scalar_two_zero : α₂.app torsionTwo = 0 := by
  ext x
  change (2 : ℕ) • x = 0
  rw [nsmul_eq_mul]
  change (2 : ZMod 2) * x = 0
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- **Degree-zero scalar two.** For $T=\mathbb Z/2\mathbb Z$,
$F=1_{\mathrm{Mod}_{\mathbb Z}}$, $α_2=2\,1_F$,
$(\mathrm R^0α_2)_T=0$.

**Hypotheses.** Ordinary right derivation in the integer-module category.

**Source.** Degree-zero comparison naturality and $(α_2)_T=0$. -/
theorem rightDerived_two_zero :
    (NatTrans.rightDerived α₂ 0).app torsionTwo = 0 := by
  apply (cancel_epi (F.toRightDerivedZero.app torsionTwo)).mp
  rw [NatTrans.rightDerived_toRightDerivedZero, torsionTwo_scalar_two_zero,
    zero_comp, comp_zero]

/-- **Surviving degree-zero cohomology.** For
$T=\mathbb Z/2\mathbb Z$, $F=1_{\mathrm{Mod}_{\mathbb Z}}$, and
localization $G$ at $S=\{3^k:k\ge0\}$, $G(\mathrm R^0F(T))\ne0$.

**Hypotheses.** The fixed integer-module setting.

**Source.** $\mathrm R^0F\cong F$ and the nonzero object $G(T)$. -/
theorem localized_cohomology_two_not_isZero :
    ¬ IsZero (G.obj ((F.rightDerived 0).obj torsionTwo)) := by
  intro h
  exact localized_torsionTwo_not_isZero
    ((G.mapIso (F.rightDerivedZeroIsoSelf.app torsionTwo)).isZero_iff.mp h)

/-- **Zero localized scalar two.** For $T=\mathbb Z/2\mathbb Z$,
$F=1_{\mathrm{Mod}_{\mathbb Z}}$, $α_2=2\,1_F$, and localization $G$
at powers of three, $G((\mathrm R^0α_2)_T)=0$.

**Hypotheses.** The fixed integer-module setting.

**Source.** The zero coefficient map and additivity of $G$. -/
theorem localized_rightDerived_two_zero :
    G.map ((NatTrans.rightDerived α₂ 0).app torsionTwo) = 0 := by
  rw [rightDerived_two_zero, CategoryTheory.Functor.map_zero]

/-- **Noninvertible localized scalar two.** For
$T=\mathbb Z/2\mathbb Z$, $F=1_{\mathrm{Mod}_{\mathbb Z}}$, $α_2=2\,1_F$,
and localization $G$ at powers of three, $G((\mathrm R^0α_2)_T)$ is not
invertible on the nonzero object $G(\mathrm R^0F(T))$.

**Hypotheses.** The fixed integer-module setting.

**Source.** A zero endomorphism of a nonzero object. -/
theorem localized_rightDerived_two_not_isIso :
    ¬ IsIso (G.map ((NatTrans.rightDerived α₂ 0).app torsionTwo)) := by
  intro h
  letI := h
  exact localized_cohomology_two_not_isZero
    (IsZero.of_epi_eq_zero
      (G.map ((NatTrans.rightDerived α₂ 0).app torsionTwo))
      localized_rightDerived_two_zero)

/-- **Noninvertible original scalar two.** For
$T=\mathbb Z/2\mathbb Z$, $F=1_{\mathrm{Mod}_{\mathbb Z}}$, $α_2=2\,1_F$,
the endomorphism $(\mathrm R^0α_2)_T$ is not invertible.

**Hypotheses.** Ordinary right derivation in integer modules.

**Source.** Localization preserves invertibility; its image is not invertible. -/
theorem original_rightDerived_two_not_isIso :
    ¬ IsIso ((NatTrans.rightDerived α₂ 0).app torsionTwo) := by
  intro h
  letI := h
  exact localized_rightDerived_two_not_isIso (by infer_instance)

/-- **Distinct scalar behavior on a survivor.** Set
$T=\mathbb Z/2\mathbb Z$, $F=1_{\mathrm{Mod}_{\mathbb Z}}$,
$S=\{3^k:k\ge0\}$, $G$ localization at $S$, and $α_j=j1_F$ for $j=2,3$.
Then $T$ is nonflat, $α_2\ne0$, $G(\mathrm R^0F(T))\ne0$; its scalar-three
map is invertible, and both original and localized scalar-two maps are not.

**Hypotheses.** These fixed coefficient data.

**Source.** The annihilator criterion, flat-module regularity, and the unit $3$
in $S^{-1}\mathbb Z$. -/
theorem surviving_nonflat_coefficient_distinguishes_scalars :
    (¬ Module.Flat ℤ (ZMod 2)) ∧ α₂ ≠ 0 ∧
      (¬ IsZero (G.obj ((F.rightDerived 0).obj torsionTwo))) ∧
      IsIso (G.map ((NatTrans.rightDerived α 0).app torsionTwo)) ∧
      (¬ IsIso (G.map ((NatTrans.rightDerived α₂ 0).app torsionTwo))) ∧
      (¬ IsIso ((NatTrans.rightDerived α₂ 0).app torsionTwo)) := by
  exact ⟨torsionTwo_not_flat, scalar_two_coefficient_ne_zero,
    localized_cohomology_two_not_isZero,
    ThreeLocalizationDerivedCoefficients.localized_rightDerived_three_isIso
      0 torsionTwo,
    localized_rightDerived_two_not_isIso, original_rightDerived_two_not_isIso⟩

end MathlibExtTest.ThreeLocalizationSurvivingDerivedCoefficients
