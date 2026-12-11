/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicTopology.StableSpectraInfinitySource
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.Localization.Predicate

/-! # The category of spectra -/

@[expose] public noncomputable section

namespace MathlibExt.Topology.CategoryOfSpectraWanted

open _root_.CategoryTheory
open MathlibExt.SpectraSource
open MathlibExt.AlgebraicTopology.StableSpectraInfinitySource

/-- The functor from symmetric spectra to the homotopy category of their infinity localization. -/
def homotopySource (S : SpectrumInfinitySource) :
    SymmetricSpectrum ⥤ S.category.toSSet.HomotopyCategory where
  obj E := SSet.HomotopyCategory.mk (S.vertex E)
  map f := SSet.HomotopyCategory.homMk ((nerve.edgeMk f).map S.source)
  map_id E := by
    rw [nerve.edgeMk_id]
    exact (congrArg SSet.HomotopyCategory.homMk
      (SSet.Edge.map_id (nerveEquiv.symm E) S.source)).trans
      (SSet.HomotopyCategory.homMk_id _)
  map_comp f g := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (SSet.HomotopyCategory.homMk_comp_homMk (h.map S.source)).symm

/-- The category of spectra `Sp` is the infinity-categorical localization of symmetric spectra
of pointed simplicial sets at stable weak equivalences. Its objects are spectra, through the
vertex bijection in `SpectrumInfinitySource`. Its homotopy category is the ordinary localization
at the same equivalences: for spectra `E` and `F`, `[E,F]` denotes
`(homotopySource S).obj E ⟶ (homotopySource S).obj F`.

Sources: M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
Sections 1 and 3, Definition 3.1.3 and Theorem 3.4.4,
https://doi.org/10.1090/S0894-0347-99-00320-3;
J. Lurie, *Higher Algebra*, September 2017, Theorem 1.3.4.20 and Proposition 1.4.3.6(1),
https://www.math.ias.edu/~lurie/papers/HA.pdf. -/
def_wanted category_of_spectra :
  { S : SpectrumInfinitySource //
    (homotopySource S).IsLocalization (fun _ _ f => IsStableEquivalence f) }

end MathlibExt.Topology.CategoryOfSpectraWanted
