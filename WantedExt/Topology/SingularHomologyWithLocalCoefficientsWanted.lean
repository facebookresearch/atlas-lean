/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Path

/-!
# Wanted: singular homology with local coefficients

The singular chain complex with coefficients in a local system of abelian groups, and its
homology, after Hatcher §3.H; for a constant system it is the ordinary singular complex.
The construction is deferred.
-/

@[expose] public section

open CategoryTheory Limits Convexity

open scoped Simplicial

universe u

namespace MathlibExt.Topology.SingularHomologyWithLocalCoefficientsWanted

noncomputable section

private def vertexValue (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (j : Fin (n + 1)) : ↑X :=
  (X.toSSetObjEquiv _) σ (StdSimplex.single j)

private def firstEdgeClass (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    Path.Homotopic.Quotient (vertexValue X σ 0) (vertexValue X σ 1) :=
  Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath (StdSimplex.single (0 : Fin (n + 2)))
      (StdSimplex.single (1 : Fin (n + 2)))).map ((X.toSSetObjEquiv _) σ).continuous)

private def edgeTransport (X : TopCat.{u}) (L : LocalCoefficientSystem.{u, u} ↑X) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    L.obj ⟨vertexValue X σ 0⟩ ≅ L.obj ⟨vertexValue X σ 1⟩ :=
  L.transport (firstEdgeClass X σ)

private theorem edgeTransport_constant (X : TopCat.{u}) (A : AddCommGrpCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    edgeTransport X (LocalCoefficientSystem.constant A) σ = Iso.refl A :=
  LocalCoefficientSystem.constant_transport A (firstEdgeClass X σ)

private theorem vertexValue_face_zero (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    vertexValue X σ 1 = vertexValue X (((TopCat.toSSet.obj X).δ 0) σ) 0 := by
  simp [vertexValue, StdSimplex.map_single]

private theorem vertexValue_face_succ (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) (hi : i ≠ 0) :
    vertexValue X (((TopCat.toSSet.obj X).δ i) σ) 0 = vertexValue X σ 0 := by
  simp [vertexValue, StdSimplex.map_single, hi]

private def faceZero (X : TopCat.{u}) (L : LocalCoefficientSystem.{u, u} ↑X)
    (C : ChainComplex AddCommGrpCat.{u} ℕ)
    (ι : ∀ (m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋m⦌),
      L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X m)
    (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X n :=
  (edgeTransport X L σ).hom ≫
    eqToHom (congrArg (fun x : ↑X => L.obj ⟨x⟩) (vertexValue_face_zero X σ)) ≫
    ι n (((TopCat.toSSet.obj X).δ 0) σ)

private def facePos (X : TopCat.{u}) (L : LocalCoefficientSystem.{u, u} ↑X)
    (C : ChainComplex AddCommGrpCat.{u} ℕ)
    (ι : ∀ (m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋m⦌),
      L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X m)
    (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) (hi : i ≠ 0) :
    L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X n :=
  eqToHom (congrArg (fun x : ↑X => L.obj ⟨x⟩)
    (vertexValue_face_succ X σ i hi).symm) ≫
    ι n (((TopCat.toSSet.obj X).δ i) σ)

private def faceComponent (X : TopCat.{u}) (L : LocalCoefficientSystem.{u, u} ↑X)
    (C : ChainComplex AddCommGrpCat.{u} ℕ)
    (ι : ∀ (m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋m⦌),
      L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X m)
    (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) :
    L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X n :=
  if hi : i = 0 then faceZero X L C ι n σ else facePos X L C ι n σ i hi

/-- **Singular homology with local coefficients.** Let `L` be a local system of abelian groups on
a space `X`. In degree `n`, the singular chain complex with coefficients in `L` is the direct sum
of the fibres `L(σ(v₀))` over the singular `n`-simplices `σ`, where `σ(v₀)` is the value of `σ`
at the zeroth vertex. On a coefficient of `σ`, the zeroth face map applies the transport along
the first edge of `σ`, while every other face keeps the coefficient at the unchanged first vertex;
the boundary map is the alternating sum of these face maps. For a constant local system with
fibre `A`, this complex is isomorphic to the ordinary singular chain complex with coefficients
in `A`. `H` is the homology of this complex in degree `n`, the singular homology `Hₙ(X; L)`
with local coefficients. Vertices are made precise as `StdSimplex.single`, and the first edge as
the image under `σ` of a chosen path in the standard simplex from vertex `0` to vertex `1`; the
space is taken in `TopCat` with all data in one universe.

Source: A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H, pp. 330–331,
for chains with coefficients in a bundle of abelian groups. Here the coefficient system may be
any functor from the fundamental groupoid of the space to abelian groups. -/
public def_wanted singularHomologyWithLocalCoefficients (X : TopCat.{u})
    (L : LocalCoefficientSystem.{u, u} ↑X) (n : ℕ) :
    { H : AddCommGrpCat.{u} //
      ∃ C : ChainComplex AddCommGrpCat.{u} ℕ,
      ∃ ι : ∀ (m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋m⦌),
          L.obj ⟨vertexValue X σ 0⟩ ⟶ C.X m,
      (∀ m, Nonempty (IsColimit (Cofan.mk _ (ι m)))) ∧
      (∀ (m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋m + 1⦌),
        ι (m + 1) σ ≫ C.d (m + 1) m =
          ∑ i : Fin (m + 2), (-1) ^ i.val • faceComponent X L C ι m σ i) ∧
      (∀ (A : AddCommGrpCat.{u}) (_ : L = LocalCoefficientSystem.constant A),
        Nonempty
          (C ≅ ((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{u}).obj A).obj X)) ∧
      H = C.homology n }

end

end MathlibExt.Topology.SingularHomologyWithLocalCoefficientsWanted
