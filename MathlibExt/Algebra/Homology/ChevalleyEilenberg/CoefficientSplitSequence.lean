/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientShortComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Scalar-module split coefficient extensions and CE exactness

A splitting of the actual scalar-module coefficient short complex
is preserved by every native exterior tensor functor. Its component
maps need not be Lie-equivariant: they give splittings in each chain
degree, which earn short exactness of the actual CE complex sequence.
No flatness or projectivity of the Lie algebra or coefficients is used.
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
variable (s : (sourceShortComplex R L f g hfg).Splitting)
local notation "MC" => ModuleCat.{max u v w} R

/-- An actual scalar-module splitting gives a native splitting in every CE coefficient degree. -/
def degreewiseSplitting (n : ℕ) :
    ((chainShortComplex R L f g hfg).map
      (HomologicalComplex.eval MC (.down ℕ) n)).Splitting := by
  rw [evaluated_eq_tensor]
  exact s.map (exteriorTensor R L n)

/-- The actual scalar-module splitting earns short exactness of the CE coefficient complexes. -/
theorem chainShortExact_of_splitting : (chainShortComplex R L f g hfg).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact (degreewiseSplitting R L f g hfg s n).shortExact

end ChevalleyEilenberg.CoefficientSequence
