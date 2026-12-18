/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningTransformations
public import MathlibExtTest.CategoryTheory.Abelian.SourceEndHigherPositiveYonedaZModFour

/-!
# Actual noncommuting source obstruction to coefficient-linear refinement

The published two-residue source has actual upper and lower shifts. Their
original products have zero and nonzero native higher boundary readouts, hence
are unequal. With the identity representation of the full opposite source-End
ring, degree-zero identity covariance would force those original shifts to
commute. Thus the additive upper-source map has no such full coefficient-linear
refinement, while its original higher boundary value remains nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext.SourceEnd
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceEndHigherPositiveYonedaZModFour

namespace MathlibExtTest.HigherExtIntertwiningNoncommutingSource

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual lower/upper source product differs from the actual upper/lower product.**
On the published `pairSource=residue⊞residue`, the original lower/upper
product has nonzero native higher boundary readout and the upper/lower product has zero readout.

Source: actual source shifts and published native positive higher boundary controls.
-/
theorem lower_upper_ne_upper_lower : lowerShift ≫ upperShift ≠ upperShift ≫ lowerShift := by
  intro he
  have hh := congrArg (fun f : pairSource ⟶ pairSource =>
    (shortExactBoundary pairSource residueSelfExtension residueSelfExtension_shortExact 0).hom
      (act pairSource residue 0 (MulOpposite.op (End.of f)) (firstClass 0))) he
  rw [upper_lower_boundary_zero] at hh
  exact lower_upper_boundary_nonzero 0 hh

/-- **The identity coefficient representation on the full source End ring fails the upper
intertwiner.**
For the actual upper source map, the coefficient `op(End.of lowerShift)` has
the original unequal lower/upper and upper/lower source products.

Source: actual noncommuting source products under the full opposite End-ring identity
representation.
-/
theorem upper_identity_intertwining_fails :
    ¬ ∀ a : (End pairSource)ᵐᵒᵖ,
      ((RingHom.id (End pairSource)ᵐᵒᵖ) a).unop.asHom ≫ upperShift =
        upperShift ≫ ((RingHom.id (End pairSource)ᵐᵒᵖ) a).unop.asHom := by
  intro h
  have he := h (MulOpposite.op (End.of lowerShift))
  exact lower_upper_ne_upper_lower he

/-- **The actual upper source map has no full source-End-linear degree-zero native refinement.**
With the identity representation on `(End pairSource)ᵐᵒᵖ`, a module morphism
agreeing with native upper precomposition would force all original coefficient source squares.

Source: actual degree-zero intertwining necessity and the published noncommuting source shifts.
-/
theorem upper_no_full_coefficient_refinement :
    ¬ ∃ f : (ModuleCat.restrictScalars (RingHom.id (End pairSource)ᵐᵒᵖ)).obj
          (object pairSource 0 pairSource) ⟶
        (ModuleCat.restrictScalars (RingHom.id (End pairSource)ᵐᵒᵖ)).obj
          (object pairSource 0 pairSource),
      ∀ α : Ext.{0} pairSource pairSource 0,
        f.hom α = (Ext.mk₀ upperShift).comp α (zero_add 0) := by
  rintro ⟨f, hf⟩
  exact upper_identity_intertwining_fails
    (coefficientPrecomposition_intertwining_necessary (RingHom.id (End pairSource)ᵐᵒᵖ)
      (RingHom.id (End pairSource)ᵐᵒᵖ) upperShift f hf)

/-- **The actual upper coefficient precomposition still has a genuine positive native higher
boundary.**
For every `n`, the additive upper source product sends the first class to the
second class, whose higher boundary is the original second-coordinate positive self-power.

Source: native additive source action and published positive higher boundary source naturality.
-/
theorem upper_native_boundary_value (n : ℕ) :
    (shortExactBoundary pairSource residueSelfExtension residueSelfExtension_shortExact n).hom
      ((Ext.mk₀ upperShift).comp (firstClass n) (zero_add n)) = secondClass (n + 1) := by
  have h := shortExactBoundary_precomp residue residueSelfExtension
    residueSelfExtension_shortExact n biprod.snd (selfPower n)
  rw [positiveBoundary_value] at h
  change (shortExactBoundary pairSource residueSelfExtension residueSelfExtension_shortExact n).hom
    (act pairSource residue n (MulOpposite.op (End.of upperShift)) (firstClass n)) = _
  rw [upper_firstClass]
  exact h

end MathlibExtTest.HigherExtIntertwiningNoncommutingSource
