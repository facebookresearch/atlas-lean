/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.IdealSheaf.ReducedImage

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

example {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] : IsReduced f.image :=
  inferInstance

example {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] :
    Set.range f.imageι = closure (Set.range f) :=
  f.range_imageι

example {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    f.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range f), isClosed_closure⟩ :=
  f.ker_eq_vanishingIdeal_of_isReduced

example {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    IsReduced f.image ∧ Set.range f.imageι = closure (Set.range f) ∧
      f.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range f), isClosed_closure⟩ :=
  f.isReduced_image_and_range_imageι_and_ker_eq_vanishingIdeal

-- A closed immersion is quasi-compact, so the results apply to it.
example {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] [IsReduced X] :
    i.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range i), isClosed_closure⟩ :=
  i.ker_eq_vanishingIdeal_of_isReduced

example {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] [IsReduced X] :
    IsReduced i.image :=
  inferInstance
