/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientConnectingOne
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroNaturality

/-!
# The CE connecting obstruction to left exactness of coinvariants

The actual degree-one connecting map followed by the earned native
H₀ coinvariant equivalence gives a map to the coefficient action-span
quotient. Its range is exactly the kernel of the induced coinvariant
map. Thus it records the obstruction to injectivity of the first
coinvariant map, and its values are the negative action-preimage
quotient classes supplied by the signed CE connecting formula.
-/

@[expose] public section
noncomputable section

open CategoryTheory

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
variable (hT : (∀ n, Module.Flat R (⋀[R]^n L)) ∨ Module.Flat R Q ∨
  Nonempty ((sourceShortComplex R L f g hfg).Splitting))
local notation "CM" => coefficientComplex R L M
local notation "CN" => coefficientComplex R L N

/-- The actual native connecting map with its target expressed as coefficient coinvariants. -/
def coinvariantConnecting : (coefficientComplex R L Q).homology 1 →ₗ[R]
    CoefficientHomologyZero.Coinvariants R L M :=
  (CoefficientHomologyZero.coinvariantsEquiv R L M).toLinearMap.comp
    (connecting R L f g hfg hS hT 0).hom

/-- The coinvariant connecting map retains the negative actual action-preimage quotient class. -/
theorem coinvariantConnecting_classOf_preimage (x : L) (m : N) (a : M)
    (ha : f a = ⁅x, m⁆) :
    coinvariantConnecting R L f g hfg hS hT
      (CoefficientHomologyOne.classOf R L Q x (g m)
        (actionCycle_of_preimage R L f g hfg x m a ha)) =
          -(CoefficientHomologyZero.actionSpan R L M).mkQ a := by
  change CoefficientHomologyZero.coinvariantsEquiv R L M
    (connecting R L f g hfg hS hT 0
      (CoefficientHomologyOne.classOf R L Q x (g m) _)) = _
  rw [connecting_classOf_preimage, map_neg, CoefficientHomologyZero.coinvariantsEquiv_classOf]

/-- The actual connecting range is precisely the failure of injectivity of the first coinvariant map. -/
theorem coinvariantConnecting_range_eq_ker :
    (coinvariantConnecting R L f g hfg hS hT).range =
      (CoefficientHomologyZero.coinvariantsMap R L f).ker := by
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    change CoefficientHomologyZero.coinvariantsMap R L f
      (CoefficientHomologyZero.coinvariantsEquiv R L M
        (connecting R L f g hfg hS hT 0 q)) = 0
    have hnat := LinearMap.congr_fun
      (CoefficientHomologyZero.coinvariantsEquiv_naturality R L f)
      (connecting R L f g hfg hS hT 0 q)
    change CoefficientHomologyZero.coinvariantsEquiv R L N
      (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 0
        (connecting R L f g hfg hS hT 0 q)) =
          CoefficientHomologyZero.coinvariantsMap R L f
            (CoefficientHomologyZero.coinvariantsEquiv R L M
              (connecting R L f g hfg hS hT 0 q)) at hnat
    rw [← hnat]
    have hzero := congrArg (fun φ => φ q) (connecting_comp R L f g hfg hS hT 0)
    rw [hzero, map_zero]
  · intro y hy
    let z := (CoefficientHomologyZero.coinvariantsEquiv R L M).symm y
    have hz : HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 0 z = 0 := by
      apply (CoefficientHomologyZero.coinvariantsEquiv R L N).injective
      have hnat := LinearMap.congr_fun
        (CoefficientHomologyZero.coinvariantsEquiv_naturality R L f) z
      change CoefficientHomologyZero.coinvariantsEquiv R L N
        (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 0 z) =
          CoefficientHomologyZero.coinvariantsMap R L f
            (CoefficientHomologyZero.coinvariantsEquiv R L M z) at hnat
      rw [hnat]
      change CoefficientHomologyZero.coinvariantsMap R L f
        (CoefficientHomologyZero.coinvariantsEquiv R L M
          ((CoefficientHomologyZero.coinvariantsEquiv R L M).symm y)) = _
      rw [LinearEquiv.apply_symm_apply, hy, map_zero]
    have hzrange : z ∈ (connecting R L f g hfg hS hT 0).hom.range := by
      rw [connecting_range_eq_ker]
      exact hz
    obtain ⟨q, hq⟩ := hzrange
    refine ⟨q, ?_⟩
    change CoefficientHomologyZero.coinvariantsEquiv R L M
      (connecting R L f g hfg hS hT 0 q) = y
    rw [hq]
    exact (CoefficientHomologyZero.coinvariantsEquiv R L M).apply_symm_apply y

/-- Coinvariants preserve the first injection precisely when its actual native connecting obstruction vanishes. -/
theorem coinvariantsMap_injective_iff :
    Function.Injective (CoefficientHomologyZero.coinvariantsMap R L f) ↔
      coinvariantConnecting R L f g hfg hS hT = 0 := by
  rw [← LinearMap.ker_eq_bot, ← coinvariantConnecting_range_eq_ker, LinearMap.range_eq_bot]

end ChevalleyEilenberg.CoefficientSequence
