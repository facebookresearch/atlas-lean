/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.CoefficientIsoTransport
public import MathlibExtTest.CategoryTheory.Derived.CompositionCoefficientModSix
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Invertible and nonmonic coefficients in actual derived readers

Use the original identity localization, native derived units and comparison
over $C=\operatorname{Module}(\mathbb Z/6)$. Their construction and original
scalar-two and scalar-three readers are retained from the earlier source.

Scalar five gives a genuine source coefficient isomorphism: its square is
the identity on every module. Native right derived isomorphism transport gives
the actual derived scalar-five isomorphism. Following it by the original
comparison is invertible. Scalar two, although nonzero, kills the original
nonzero element three; the corresponding comparison reader is not monic.

These conclusions concern actual native coefficient and comparison maps.
They assume neither comparison invertibility nor scalar regularity.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open MathlibExtTest.DerivedCompositionCoefficientModSix

namespace MathlibExtTest.DerivedCompositionCoefficientIsoModSix

private theorem scalar_five_twice (V : C) (x : V) :
    (5 : ℕ) • ((5 : ℕ) • x) = x := by
  calc
    _ = (5 : ZMod 6) • ((5 : ZMod 6) • x) := by
      simp only [Nat.cast_smul_eq_nsmul]
    _ = ((5 : ZMod 6) * (5 : ZMod 6)) • x := (smul_smul _ _ _).symm
    _ = (1 : ZMod 6) • x := congrArg (fun r : ZMod 6 => r • x)
      (by decide : (5 : ZMod 6) * (5 : ZMod 6) = 1)
    _ = x := one_smul _ _

/-- **Scalar five is an actual source coefficient isomorphism.**
The isomorphism $p_5:I\cong I$ has hom and inverse both equal to $5\,1_I$.
For every original $\mathbb Z/6$ module, $(5\cdot5)x=x$ proves its inverse laws.
This is a literal nonidentity coefficient isomorphism, not an expected transport input.

Source: derived here. -/
def coefficientFiveIso : I ≅ I where
  hom := (5 : ℕ) • 𝟙 I
  inv := (5 : ℕ) • 𝟙 I
  hom_inv_id := by
    apply NatTrans.ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (5 : ℕ) • ((5 : ℕ) • x) = x
    exact scalar_five_twice V x
  inv_hom_id := by
    apply NatTrans.ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (5 : ℕ) • ((5 : ℕ) • x) = x
    exact scalar_five_twice V x

/-- **Native right derived transport gives the actual scalar-five isomorphism.**
The isomorphism $r_5:I\cong I$ is the native derived image of the source
isomorphism $p_5$ through the original identity localization and units.
The construction uses the actual right derived universal property.

Source: derived here. -/
def derivedFiveIso : I ≅ I :=
  Functor.rightDerivedNatIso I I unit unit W
    (Functor.isoWhiskerRight coefficientFiveIso I)

/-- **The earned isomorphism has the original derived scalar reader as its hom.**
The equality is $(r_5)_{\rm hom}=r(5\,1_I)$, where the right side is the
original native derived scalar transformation.

Source: derived here. -/
theorem derivedFiveIso_hom : derivedFiveIso.hom = derivedScalar 5 := rfl

/-- **The scalar-five comparison reader is invertible on every original module.**
For each $V$, the actual reader $\kappa_V\circ(r_5)_V$ is an isomorphism.
The native coefficient isomorphism supplies the first factor and the original
comparison has its retained identity-component readout.

Source: derived here. -/
theorem actual_reader_five_isIso (V : C) :
    IsIso ((derivedScalar 5).app V ≫ comparison.app V) := by
  rw [comparison_component, Category.comp_id, ← derivedFiveIso_hom]
  infer_instance

/-- **The actual scalar-five comparison reader squares to the identity.**
For each $V$, applying $\kappa_V\circ(r_5)_V$ twice gives $1_V$.
This retains the original comparison and the earned native coefficient inverse.

Source: derived here. -/
theorem actual_reader_five_twice (V : C) :
    ((derivedScalar 5).app V ≫ comparison.app V) ≫
        ((derivedScalar 5).app V ≫ comparison.app V) = 𝟙 V := by
  rw [comparison_component, Category.comp_id]
  change (derivedFiveIso.hom ≫ derivedFiveIso.inv).app V = (𝟙 I).app V
  exact congrArg (fun τ => τ.app V) derivedFiveIso.hom_inv_id

/-- **The actual nonidentity invertible reader sends one to five.**
On the original regular module $V=\mathbb Z/6$,
$(\kappa_V\circ(r_5)_V)(1)=5$.

Source: derived here. -/
theorem actual_reader_five_value :
    ((derivedScalar 5).app regular ≫ comparison.app regular).hom (1 : ZMod 6) = 5 := by
  rw [comparison_component, Category.comp_id]
  simpa only [derivedScalar_apply] using
    (by decide : (5 : ℕ) • (1 : ZMod 6) = 5)

/-- **The scalar-five reader is distinct from the identity on the original regular module.**
The actual map $\kappa_V\circ(r_5)_V$ differs from $1_V$, since its value
on one is five and $5\ne1$ in $\mathbb Z/6$.

Source: derived here. -/
theorem actual_reader_five_ne_identity :
    (derivedScalar 5).app regular ≫ comparison.app regular ≠ 𝟙 regular := by
  intro h
  have hv := congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6)) h
  have hc : (5 : ZMod 6) = 1 := by
    simpa only [actual_reader_five_value, ModuleCat.hom_id, LinearMap.id_apply] using hv
  exact (by decide : (5 : ZMod 6) ≠ 1) hc

/-- **The actual scalar-two comparison reader is not injective.**
On the original regular module, the nonzero element three and zero have the
same image under $\kappa_V\circ r(2\,1_I)_V$, because $2\cdot3=0$.
This exhibits an actual coefficient obstruction over the zero-divisor base.

Source: derived here. -/
theorem actual_reader_two_not_injective :
    ¬ Function.Injective (fun x : ZMod 6 =>
      ((derivedScalar 2).app regular ≫ comparison.app regular).hom x) := by
  intro h
  have hc : (3 : ZMod 6) = 0 := h (by
    simpa only [comparison_component, Category.comp_id, derivedScalar_apply] using
      (by decide : (2 : ℕ) • (3 : ZMod 6) = (2 : ℕ) • (0 : ZMod 6)))
  exact (by decide : (3 : ZMod 6) ≠ 0) hc

/-- **The actual scalar-two comparison reader is not monic.**
The original module morphism $\kappa_V\circ r(2\,1_I)_V$ is not a mono.
The native module-category mono criterion converts the explicit noninjectivity
of its original regular-module readout into this categorical conclusion.

Source: derived here. -/
theorem actual_reader_two_not_mono :
    ¬ Mono ((derivedScalar 2).app regular ≫ comparison.app regular) := by
  intro h
  exact actual_reader_two_not_injective ((ModuleCat.mono_iff_injective _).mp h)

end MathlibExtTest.DerivedCompositionCoefficientIsoModSix
