/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
public import MathlibExt.Topology.Category.PointedTopCat
public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Homotopy groups as functors on pointed spaces

A based continuous map acts by postcomposition on cubical representatives. The functor takes
values in groups in positive degree and in commutative groups in degrees at least two. In
degree one the identification with the ordinary loop fundamental group is natural.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.1, pp. 34–35,
  and §4.1, pp. 340 and 342. Page numbers here are those of that edition.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology HomotopyGroup
open scoped Topology.Homotopy

universe u

namespace PointedTopCat

/-- **Functoriality of the positive homotopy groups.** For each integer $k\ge 1$, taking the
$k$-th homotopy group is a functor from pointed topological spaces to groups. A map $f$ that
preserves the basepoint sends the class of a cubical map $p$ constant on its boundary to the
class of $f\circ p$. The induced homomorphisms satisfy $(g\circ f)_*=g_*\circ f_*$ and
$(\mathrm{id})_*=\mathrm{id}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 342. -/
def homotopyGroupFunctor (n : ℕ) : PointedTopCat.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (π_ (n + 1) X.right (X.hom PUnit.unit))
  map f := GrpCat.ofHom (mapOfEqMonoidHom (N := Fin (n + 1)) f.right.hom (map_basepoint f))
  map_id X := GrpCat.ext fun a ↦ congrFun (mapOfEq_id (N := Fin (n + 1)) (x := X.hom .unit)) a
  map_comp f g := GrpCat.ext fun a ↦ congrFun
    (mapOfEq_comp (N := Fin (n + 1)) g.right.hom f.right.hom (map_basepoint g) (map_basepoint f)) a

@[simp] theorem homotopyGroupFunctor_map_mk (n : ℕ) {X Y : PointedTopCat.{u}} (f : X ⟶ Y)
    (p : Ω^ (Fin (n + 1)) X.right (X.hom .unit)) :
    (homotopyGroupFunctor n).map f (⟦p⟧ : π_ (n + 1) X.right (X.hom .unit)) =
      (⟦GenLoop.mapOfEq f.right.hom (map_basepoint f) p⟧ : π_ (n + 1) Y.right (Y.hom .unit)) :=
  rfl

/-- **Higher homotopy groups as a functor to abelian groups.** In degrees $k\ge 2$ the
homotopy-group functor takes values in abelian groups, with the same postcomposition maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340 and 342. -/
def higherHomotopyGroupFunctor (n : ℕ) : PointedTopCat.{u} ⥤ CommGrpCat.{u} where
  obj X := CommGrpCat.of (π_ (n + 2) X.right (X.hom .unit))
  map f := CommGrpCat.ofHom (mapOfEqMonoidHom (N := Fin (n + 2)) f.right.hom (map_basepoint f))
  map_id X := CommGrpCat.ext fun a ↦ congrFun (mapOfEq_id (N := Fin (n + 2)) (x := X.hom .unit)) a
  map_comp f g := CommGrpCat.ext fun a ↦ congrFun
    (mapOfEq_comp (N := Fin (n + 2)) g.right.hom f.right.hom (map_basepoint g) (map_basepoint f)) a

@[simp] theorem higherHomotopyGroupFunctor_forget (n : ℕ) :
    higherHomotopyGroupFunctor.{u} n ⋙ forget₂ CommGrpCat GrpCat = homotopyGroupFunctor (n + 1) :=
  rfl

/-- **The fundamental group functor on pointed spaces.** Taking the group of based loops modulo
homotopy relative to the endpoints is functorial for basepoint-preserving continuous maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §1.1, pp. 34–35, and §4.1, p. 342. -/
def fundamentalGroupFunctor : PointedTopCat.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (FundamentalGroup X.right (X.hom .unit))
  map f := GrpCat.ofHom (FundamentalGroup.mapOfEq f.right.hom (map_basepoint f))
  map_id X := congrArg GrpCat.ofHom (FundamentalGroup.mapOfEq_id (X.hom .unit) rfl)
  map_comp f g := congrArg GrpCat.ofHom (FundamentalGroup.mapOfEq_comp _ _
    (map_basepoint f) (map_basepoint g) (map_basepoint (f ≫ g)))

end PointedTopCat

namespace HomotopyGroup

/-- Postcomposition on one-dimensional cubes agrees with postcomposition on ordinary loops. -/
theorem pi1MulEquivFundamentalGroup_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (a : π_ 1 X x) :
    pi1MulEquivFundamentalGroup (mapOfEq f h a) =
      FundamentalGroup.mapOfEq f h (pi1MulEquivFundamentalGroup a) := by
  subst y
  induction a using Quotient.inductionOn with | _ p =>
    rw [FundamentalGroup.mapOfEq_apply]; rfl

end HomotopyGroup

namespace PointedTopCat

/-- **The first homotopy group is naturally the fundamental group.** The isomorphisms sending
one-dimensional cubical classes to ordinary based-loop classes commute with the homomorphisms
induced by every based continuous map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340 and 342, for the loop description and postcomposition. -/
def firstHomotopyGroupIsoFundamentalGroup : homotopyGroupFunctor.{u} 0 ≅ fundamentalGroupFunctor :=
  NatIso.ofComponents (fun X ↦ MulEquiv.toGrpIso (X := (homotopyGroupFunctor 0).obj X)
    (Y := fundamentalGroupFunctor.obj X) (pi1MulEquivFundamentalGroup (X := X.right)
      (x := X.hom .unit))) (by
    intro X Y f
    apply GrpCat.ext
    intro a
    exact pi1MulEquivFundamentalGroup_mapOfEq f.right.hom (map_basepoint f) a)

@[simp] theorem firstHomotopyGroupIsoFundamentalGroup_hom_app (X : PointedTopCat.{u})
    (a : π_ 1 X.right (X.hom .unit)) :
    firstHomotopyGroupIsoFundamentalGroup.hom.app X a = pi1MulEquivFundamentalGroup a := rfl

end PointedTopCat
