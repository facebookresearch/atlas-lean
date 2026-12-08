/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientCoinvariantConnecting
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyRankOne
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Rank-one coefficient transgression from a linear section

For a free rank-one Lie algebra, a scalar-linear section of the
coefficient quotient lifts the generator action on invariant
coefficients into the actual kernel of the quotient. The native
coefficient kernel property earns its unique first-coefficient lift.
Minus that lift, modulo the Lie-action span, is exactly the actual CE
connecting map in invariant and coinvariant coordinates. Its quotient
value is independent of the chosen linear section. A Lie-equivariant
section makes the transgression vanish.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ChevalleyEilenberg.CoefficientSequence

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable {M N Q : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q]
variable (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ Q) (hfg : g.comp f = 0)
variable (hS : (sourceShortComplex R L f g hfg).ShortExact)
variable (e : R ≃ₗ[R] L)
variable (s : Q →ₗ[R] N) (hs : g.toLinearMap.comp s = LinearMap.id)
local notation "I" => LieModule.maxTrivSubmodule R L Q

private theorem rankOneExteriorFlat (n : ℕ) : Module.Flat R (⋀[R]^n L) := by
  letI : Module.Projective R L := Module.Projective.of_split e.symm.toLinearMap e.toLinearMap
    (by ext x; exact e.apply_symm_apply x)
  exact exterior_terms_flat_of_projective R L n

private def sectionAction : I →ₗ[R] g.toLinearMap.ker :=
  ((CoefficientHomologyOne.cyclicOperator R L N e).comp
    (s.comp (LieModule.maxTrivSubmodule R L Q).toSubmodule.subtype)).codRestrict _ (fun q => by
      change g ⁅e 1, s q⁆ = 0
      rw [g.map_lie]
      have h := LinearMap.congr_fun hs q.val
      change g (s q) = q.val at h
      rw [h]
      exact q.property (e 1))

/-- The native coefficient kernel earns the unique first-coefficient action lift from invariant quotients. -/
def actionLift : I →ₗ[R] M := by
  letI : Mono (sourceShortComplex R L f g hfg).f := hS.mono_f
  exact (KernelFork.IsLimit.lift' hS.exact.fIsKernel
    (ModuleCat.ofHom (g.toLinearMap.ker.subtype.comp (sectionAction R L g e s hs)))
    (by ext q; exact (sectionAction R L g e s hs q).property)).1.hom

/-- The earned lift has its actual generator-action value under the coefficient inclusion. -/
theorem actionLift_spec (q : I) :
    f (actionLift R L f g hfg hS e s hs q) = ⁅e 1, s q⁆ := by
  letI : Mono (sourceShortComplex R L f g hfg).f := hS.mono_f
  have h := (KernelFork.IsLimit.lift' hS.exact.fIsKernel
    (ModuleCat.ofHom (g.toLinearMap.ker.subtype.comp (sectionAction R L g e s hs)))
    (by ext q; exact (sectionAction R L g e s hs q).property)).2
  exact congrArg (fun φ => φ q) h

/-- Minus the earned action lift, modulo the actual Lie-action span, is the coefficient transgression. -/
def sectionTransgression : I →ₗ[R] CoefficientHomologyZero.Coinvariants R L M :=
  -((CoefficientHomologyZero.actionSpan R L M).mkQ.comp (actionLift R L f g hfg hS e s hs))

/-- The linear-section transgression is the actual native CE connecting map in invariant/coinvariant coordinates. -/
theorem sectionTransgression_eq_native :
    sectionTransgression R L f g hfg hS e s hs =
      (coinvariantConnecting R L f g hfg hS
        (Or.inl (rankOneExteriorFlat R L e))).comp
          (CoefficientHomologyOne.rankOneEquiv R L Q e).symm.toLinearMap := by
  ext q
  have h := coinvariantConnecting_classOf_preimage R L f g hfg hS
    (Or.inl (rankOneExteriorFlat R L e)) (e 1) (s q)
      (actionLift R L f g hfg hS e s hs q) (actionLift_spec R L f g hfg hS e s hs q)
  have hsq := LinearMap.congr_fun hs q.val
  change g (s q) = q.val at hsq
  rw [hsq] at h
  change -(CoefficientHomologyZero.actionSpan R L M).mkQ
    (actionLift R L f g hfg hS e s hs q) =
      coinvariantConnecting R L f g hfg hS (Or.inl (rankOneExteriorFlat R L e))
        ((CoefficientHomologyOne.rankOneEquiv R L Q e).symm q)
  rw [CoefficientHomologyOne.rankOneEquiv_symm_apply]
  exact h.symm

/-- Actual transgression in coefficient coinvariants is independent of the scalar-linear section. -/
theorem sectionTransgression_independent (t : Q →ₗ[R] N)
    (ht : g.toLinearMap.comp t = LinearMap.id) :
    sectionTransgression R L f g hfg hS e s hs =
      sectionTransgression R L f g hfg hS e t ht := by
  rw [sectionTransgression_eq_native, sectionTransgression_eq_native]

/-- A Lie-equivariant coefficient section makes the earned transgression vanish. -/
theorem sectionTransgression_eq_zero_of_lie_section (t : Q →ₗ⁅R,L⁆ N)
    (ht : g.toLinearMap.comp t.toLinearMap = LinearMap.id) :
    sectionTransgression R L f g hfg hS e t.toLinearMap ht = 0 := by
  ext q
  have ha : actionLift R L f g hfg hS e t.toLinearMap ht q = 0 := by
    apply hS.moduleCat_injective_f
    rw [actionLift_spec, ← t.map_lie, q.property (e 1), map_zero, map_zero]
  change -(CoefficientHomologyZero.actionSpan R L M).mkQ
    (actionLift R L f g hfg hS e t.toLinearMap ht q) = 0
  rw [ha, map_zero, neg_zero]

end ChevalleyEilenberg.CoefficientSequence
