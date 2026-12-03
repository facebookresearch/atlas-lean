/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VanishingIdeal

/-!
# The scheme theoretic image of a reduced scheme

For a quasi-compact morphism of schemes `f : X ⟶ Y`, the scheme theoretic image `f.image` is the
closed subscheme of `Y` cut out by the kernel `f.ker` of `𝒪_Y → f_* 𝒪_X`. When `X` is reduced, this
kernel is the ideal sheaf of functions vanishing on the closure of the image of `f`, so the scheme
theoretic image is the reduced induced closed subscheme on that closure.

## Main results

* `AlgebraicGeometry.Scheme.Hom.range_imageι`: for quasi-compact `f`, the underlying set of the
  scheme theoretic image is the closure of the image of `f`.
* `AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_of_isReduced`: for quasi-compact `f` with
  reduced source, `f.ker` is the vanishing ideal of the closure of the image of `f`.
* `AlgebraicGeometry.Scheme.Hom.isReduced_image`: the scheme theoretic image of a quasi-compact
  morphism with reduced source is reduced.
* `AlgebraicGeometry.Scheme.Hom.isReduced_image_and_range_imageι_and_ker_eq_vanishingIdeal`: the
  three statements together.

## References

* The Stacks Project, Lemma 29.6.1 (Tag 01R6), the scheme theoretic image; Lemma 29.6.3
  (Tag 01R8), (1), (2) and (4), its ideal sheaf for a quasi-compact morphism and the density of the
  image; Lemma 29.6.7 (Tag 056B), the scheme theoretic image of a reduced scheme is the reduced
  induced scheme structure on the closure of the image.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For a quasi-compact morphism of schemes `f : X ⟶ Y`, the underlying set of the scheme theoretic
image of `f` is the closure of the image of `f` (The Stacks Project, Lemma 29.6.3 (Tag 01R8), (2)
and (4)). -/
theorem range_imageι [QuasiCompact f] : Set.range f.imageι = closure (Set.range f) := by
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, f.support_ker]

/-- The kernel of a quasi-compact morphism of schemes `f : X ⟶ Y` with reduced source is the ideal
sheaf of functions vanishing on the closure of the image of `f`. -/
theorem ker_eq_vanishingIdeal_of_isReduced [QuasiCompact f] [IsReduced X] :
    f.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range f), isClosed_closure⟩ := by
  have hsupp : f.ker.support = ⟨closure (Set.range f), isClosed_closure⟩ :=
    Closeds.ext f.support_ker
  refine le_antisymm ?_ ?_
  · rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.le_radical _
  · exact Scheme.IdealSheafData.vanishingIdeal_le_ker _ f subset_closure

/-- The scheme theoretic image of a quasi-compact morphism of schemes with reduced source is
reduced. -/
instance isReduced_image [QuasiCompact f] [IsReduced X] : IsReduced f.image := by
  change IsReduced f.ker.subscheme
  rw [f.ker_eq_vanishingIdeal_of_isReduced]
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

/-- **The scheme theoretic image of a reduced scheme.** Let `f : X ⟶ Y` be a quasi-compact morphism
of schemes with `X` reduced, and let `f.image` be its scheme theoretic image, the closed subscheme
of `Y` cut out by the kernel `f.ker` of `𝒪_Y → f_* 𝒪_X`. Then `f.image` is reduced, its underlying
set (the range of the closed immersion `f.imageι`) is the closure of the image of `f`, and `f.ker`
is the ideal sheaf of functions vanishing on that closure: `f.image` is the reduced induced closed
subscheme on the closure of the image of `f`.

The Stacks Project, Lemma 29.6.7 (Tag 056B), with Lemma 29.6.1 (Tag 01R6) for the scheme theoretic
image and Lemma 29.6.3 (Tag 01R8), (1), (2) and (4), for its ideal sheaf and underlying set when `f`
is quasi-compact. -/
theorem isReduced_image_and_range_imageι_and_ker_eq_vanishingIdeal [QuasiCompact f]
    [IsReduced X] :
    IsReduced f.image ∧ Set.range f.imageι = closure (Set.range f) ∧
      f.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range f), isClosed_closure⟩ :=
  ⟨f.isReduced_image, f.range_imageι, f.ker_eq_vanishingIdeal_of_isReduced⟩

end AlgebraicGeometry.Scheme.Hom
