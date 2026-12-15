/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.EilenbergSteenrod
public import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal
public import MathlibExt.Topology.Category.TopCat.Subspace
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maps of Euclidean pairs and their homology

Pairs `(ℝˢ, A)`, maps of such pairs given by continuous self-maps of `ℝˢ` sending `A` into `B`,
and the homotopy invariance of the maps they induce on integral relative singular homology in
degree `s`. These are the ingredients of a local degree for maps `ℝˢ → ℝˢ`.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  pp. 118–119 (maps of pairs and homotopy invariance). Page numbers here are those of that
  edition.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology AlgebraicTopology

namespace GlobalDeterminantCriterion

variable {s : ℕ}

/-- The pair `(ℝˢ, A)`. -/
abbrev subPair (s : ℕ) (A : Set (EuclideanSpace ℝ (Fin s))) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (EuclideanSpace ℝ (Fin s))) A

/-- Integral relative singular homology in degree `s`. -/
abbrev Hs (s : ℕ) : TopPair.{0} ⥤ AddCommGrpCat.{0} :=
  relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) s

/-- A continuous self-map of `ℝˢ` sending `A` into `B`, as a map of pairs. -/
def pairMap (f : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    {A B : Set (EuclideanSpace ℝ (Fin s))} (h : MapsTo f A B) : subPair s A ⟶ subPair s B :=
  TopPair.ofHom (TopCat.ofHom f) (TopCat.subspaceMap (TopCat.ofHom f) h) (by ext; rfl)

/-- **Homotopy invariance for maps of Euclidean pairs.** A homotopy of continuous self-maps of
`ℝˢ` that sends `A` into `B` at every time induces equal maps on relative homology. -/
theorem Hs_map_eq_of_homotopy {f g : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s))}
    (H : ContinuousMap.Homotopy f g) {A B : Set (EuclideanSpace ℝ (Fin s))}
    (h : ∀ t, MapsTo (fun y => H (t, y)) A B) (hf : MapsTo f A B) (hg : MapsTo g A B) :
    (Hs s).map (pairMap f hf) = (Hs s).map (pairMap g hg) := by
  let Hsnd : ContinuousMap.Homotopy (TopCat.subspaceMap (TopCat.ofHom f) hf).hom
      (TopCat.subspaceMap (TopCat.ofHom g) hg).hom :=
    { toFun := fun p => ⟨H (p.1, p.2.1), h p.1 p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun a => Subtype.ext (by simp; rfl)
      map_one_left := fun a => Subtype.ext (by simp; rfl) }
  exact relativeSingularHomologyFunctor_map_eq_of_homotopy (AddCommGrpCat.of ℤ)
    { fst := H, snd := Hsnd, w := by ext; rfl } s

end GlobalDeterminantCriterion
