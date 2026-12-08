/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientFlatExteriorSequence
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientPureSequence
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientSplitSequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The earned native CE coefficient homology sequence

An actual short exact coefficient sequence gives the native CE
homology sequence when every exterior term is flat, the coefficient
quotient is flat, or the scalar-module sequence is split. Each alternative first earns short
exactness of the actual complexes. The resulting connecting map,
exact six-object segment and kernel/image equations reuse the native
homology-sequence construction, rather than a separate CE sequence.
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
local notation "CQ" => coefficientComplex R L Q
local notation "MC" => ModuleCat.{max u v w} R

/-- Each actual tensor-exactness hypothesis earns the native short exact CE complex sequence. -/
theorem earnedShortExact : (chainShortComplex R L f g hfg).ShortExact := by
  rcases hT with hE | hQ | hsplit
  · exact chainShortExact R L f g hfg hS hE
  · letI : Module.Flat R Q := hQ
    exact chainShortExact_of_flat_quotient R L f g hfg hS
  · obtain ⟨s⟩ := hsplit
    exact chainShortExact_of_splitting R L f g hfg s

/-- The actual native connecting map for a short exact CE coefficient sequence. -/
def connecting (n : ℕ) : CQ.homology (n + 1) ⟶ CM.homology n :=
  (earnedShortExact R L f g hfg hS hT).δ (n + 1) n rfl

/-- The exact six-object CE homology segment, using the native chosen homology objects and arrows. -/
def segment (n : ℕ) : ComposableArrows MC 5 :=
  HomologicalComplex.HomologySequence.composableArrows₅
    (earnedShortExact R L f g hfg hS hT) (n + 1) n rfl

/-- Every native CE homology segment is exact under the earned input hypotheses. -/
theorem segment_exact (n : ℕ) : (segment R L f g hfg hS hT n).Exact :=
  HomologicalComplex.HomologySequence.composableArrows₅_exact
    (earnedShortExact R L f g hfg hS hT) (n + 1) n rfl

/-- The native connecting map lands in the kernel of the actual first-coefficient homology map. -/
@[reassoc (attr := simp)] theorem connecting_comp (n : ℕ) :
    connecting R L f g hfg hS hT n ≫
      HomologicalComplex.homologyMap (coefficientComplexMap R L M f) n = 0 :=
  (earnedShortExact R L f g hfg hS hT).δ_comp (n + 1) n rfl

/-- Classes coming from the middle coefficient module have zero native connecting image. -/
@[reassoc (attr := simp)] theorem comp_connecting (n : ℕ) :
    HomologicalComplex.homologyMap (coefficientComplexMap R L N g) (n + 1) ≫
      connecting R L f g hfg hS hT n = 0 :=
  (earnedShortExact R L f g hfg hS hT).comp_δ (n + 1) n rfl

/-- The native connecting range is the kernel of the actual first-coefficient homology map. -/
theorem connecting_range_eq_ker (n : ℕ) :
    (connecting R L f g hfg hS hT n).hom.range =
      (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) n).hom.ker :=
  ((earnedShortExact R L f g hfg hS hT).homology_exact₁ (n + 1) n rfl).moduleCat_range_eq_ker

/-- The actual middle-to-quotient homology range is precisely the native connecting kernel. -/
theorem homologyMap_range_eq_connecting_ker (n : ℕ) :
    (HomologicalComplex.homologyMap (coefficientComplexMap R L N g) (n + 1)).hom.range =
      (connecting R L f g hfg hS hT n).hom.ker :=
  ((earnedShortExact R L f g hfg hS hT).homology_exact₃ (n + 1) n rfl).moduleCat_range_eq_ker

end ChevalleyEilenberg.CoefficientSequence
