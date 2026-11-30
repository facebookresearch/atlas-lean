/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sheaves.Godement

/-!
# Tests for the acyclicity of flasque sheaves
-/

@[expose] public section

open CategoryTheory Limits TopCat TopologicalSpace MathlibExt.Topology.Sheaves

namespace MathlibExtTest.Topology.Sheaves.FlasqueAcyclic

variable {X : TopCat.{0}}

-- An injective sheaf is flasque, hence has vanishing `H¹`.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [Injective F] : TopCat.Sheaf.IsFlasque F :=
  injective_isFlasque F

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [Injective F] : Subsingleton (CategoryTheory.Sheaf.H F 1) :=
  haveI := injective_isFlasque F
  subsingleton_sheafH_one_of_isFlasque F

-- The main theorem: a flasque sheaf is acyclic in every positive degree.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [TopCat.Sheaf.IsFlasque F] (n : ℕ) : Subsingleton (CategoryTheory.Sheaf.H F (n + 1)) :=
  subsingleton_sheafH_succ_of_isFlasque n F

-- A flasque sheaf has a flasque shift resolution, its own Godement tower.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [TopCat.Sheaf.IsFlasque F] : FlasqueShiftResolution (X := X) F :=
  flasqueShiftResolution_of_isFlasque F

-- The Godement sheaf of any sheaf is flasque, and the unit into it is a monomorphism.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    TopCat.Sheaf.IsFlasque (godementSheaf F) :=
  godementSheaf_isFlasque F

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    Mono (godementUnit F) :=
  godementUnit_mono F

-- The Godement complex is short exact with flasque middle term.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ) :
    (godementComplex F n).ShortExact :=
  godementComplex_shortExact F n

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ) :
    TopCat.Sheaf.IsFlasque (godementComplex F n).X₂ :=
  godementComplex_isFlasque_middle F n

end MathlibExtTest.Topology.Sheaves.FlasqueAcyclic
