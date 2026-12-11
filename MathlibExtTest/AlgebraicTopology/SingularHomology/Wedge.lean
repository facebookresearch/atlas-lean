/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Wedge
import Mathlib.Data.ZMod.Basic

/-! # Tests for the reduced wedge isomorphism -/

open AlgebraicTopology CategoryTheory Limits Set Topology

private abbrev two : PointedTopCat.{0} :=
  Under.mk (TopCat.ofHom (ContinuousMap.const PUnit false) : TopCat.of PUnit ⟶ TopCat.of Bool)

private lemma goodFalse : IsGoodPair ({false} : Set Bool) := by
  let A : Set Bool := {false}
  exact ⟨⟨false, rfl⟩, isClosed_discrete _, A, (isOpen_discrete A).mem_nhdsSet.mpr subset_rfl,
    ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun x => x.property, fun _ _ _ => rfl⟩

-- Infinitely many disconnected summands, reduced degree zero, and torsion coefficients.
example : IsIso (Sigma.desc fun j : ℕ =>
    (reducedSingularHomologyFunctor _ (AddCommGrpCat.of (ZMod 2)) 0).map
      (pointedWedgeInclusion (fun _ : ℕ => two) j).right) :=
  isIso_reducedSingularHomology_wedge_nat _ (fun _ => goodFalse) _ 0

-- The inverse sends the class coming from a specified summand back to that summand.
example (j : ℕ) :
    let Y := fun _ : ℕ => two
    let F := (singularHomologyIntData _ (AddCommGrpCat.of ℤ)).reducedH 0
    let f := Sigma.desc fun k => F.map (pointedWedgeInclusion Y k)
    ∃ g, F.map (pointedWedgeInclusion Y j) ≫ g = Sigma.ι (fun k => F.obj (Y k)) j ∧
      f ≫ g = 𝟙 _ := by
  intro Y F f
  have : IsIso f := isIso_reducedSingularHomology_wedge Y (fun _ => goodFalse) _ 0
  refine ⟨inv f, ?_, IsIso.hom_inv_id f⟩
  calc
    _ = (Sigma.ι (fun k => F.obj (Y k)) j ≫ f) ≫ inv f :=
      congrArg (· ≫ inv f) (Sigma.ι_comp_desc (fun k => F.map (pointedWedgeInclusion Y k)) j).symm
    _ = _ := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

-- The empty pointed wedge has zero reduced homology, also in degree -1.
example (G : AddCommGrpCat.{0}) :
    IsZero (((singularHomologyIntData _ G).reducedH (-1)).obj
      (pointedWedge (fun e : Empty => e.elim))) := by
  let Y := fun e : Empty => (e.elim : PointedTopCat.{0})
  let F := (singularHomologyIntData _ G).reducedH (-1)
  let f := Sigma.desc fun j => F.map (pointedWedgeInclusion Y j)
  have : IsIso f := isIso_reducedSingularHomology_wedge Y (fun e => e.elim) G (-1)
  have hz : IsZero (∐ fun j => F.obj (Y j)) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro e
    exact e.elim
  exact hz.of_iso (asIso f).symm

-- The topology is that of the pointed coproduct, without goodness assumptions.
example {J : Type} (Y : J → PointedTopCat) (T : PointedTopCat) (f : ∀ i, Y i ⟶ T) (j : J) :
    pointedWedgeInclusion Y j ≫ Cofan.IsColimit.desc (pointedWedgeIsCoproduct Y) f = f j :=
  Cofan.IsColimit.fac (pointedWedgeIsCoproduct Y) f j
