/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientShortComplex
public import MathlibExt.Algebra.Category.ModuleCat.FlatShortExact

/-!
# Pure coefficient extensions and actual CE short exact sequences

A flat coefficient quotient makes its short exact sequence pure for
every tensor coefficient. Applying the existing native pure-sequence
theorem to each exterior degree earns a short exact sequence of the
actual CE coefficient complexes. This alternative requires no flatness
or projectivity of the Lie algebra and no flatness of the first two
coefficient modules.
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
local notation "MC" => ModuleCat.{max u v w} R

/-- A flat actual coefficient quotient preserves the native coefficient extension in every exterior degree. -/
theorem degreewise_shortExact_of_flat_quotient [Module.Flat R Q] (n : ℕ) :
    ((chainShortComplex R L f g hfg).map
      (HomologicalComplex.eval MC (.down ℕ) n)).ShortExact := by
  rw [evaluated_eq_tensor]
  exact hS.moduleCat_map_tensor (ModuleCat.of R (⋀[R]^n L))

/-- A flat actual coefficient quotient earns the native short exact sequence of CE complexes. -/
theorem chainShortExact_of_flat_quotient [Module.Flat R Q] :
    (chainShortComplex R L f g hfg).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact degreewise_shortExact_of_flat_quotient R L f g hfg hS n

end ChevalleyEilenberg.CoefficientSequence
