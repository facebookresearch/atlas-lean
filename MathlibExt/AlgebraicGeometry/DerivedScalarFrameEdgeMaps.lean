/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels

/-!
# Edge maps of a scalar-frame interval

An edge of the underived moduli space over a commutative `k`-algebra `A` is a DG functor out of the
degree-one frame category, and the image of the interval arrow of a scalar frame under it is a
closed degree-zero map of modules (`frameEdgeModuleImage`). Its endpoints are the modules at the
two endpoint objects of the frame, which agree with the vertex modules of the two faces of the edge
because the face maps `δ 1, δ 0 : ⦋0⦌ ⟶ ⦋1⦌` are the constant maps at `0` and `1`
(`frameEdgeModuleImage_source`, `frameEdgeModuleImage_target`). Transporting the image along these
equalities (`transportDGHom`) gives the requested edge maps (`classical_scalar_frame_edge_maps`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k]

section Transport

variable {C : Type*} [DGCategory k C]

/-- A degree-zero DG morphism transported along equalities of its source and target. -/
def transportDGHom {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') (f : DGHom k 0 X Y) :
    DGHom k 0 X' Y' := by
  subst hX
  subst hY
  exact f

/-- A transported DG morphism is heterogeneously equal to the original one. -/
theorem transportDGHom_heq {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') (f : DGHom k 0 X Y) :
    HEq (transportDGHom hX hY f) f := by
  subst hX
  subst hY
  rfl

/-- A transported DG morphism is closed when the original one is. -/
theorem dgDifferential_transportDGHom {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    (f : DGHom k 0 X Y) (hf : dgDifferential k 0 f = 0) :
    dgDifferential k 0 (transportDGHom hX hY f) = 0 := by
  subst hX
  subst hY
  exact hf

end Transport

/-- The face `δ 1 : ⦋0⦌ ⟶ ⦋1⦌` is the constant map at `0`. -/
theorem simplex_δ_one_eq_const : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :=
  SimplexCategory.eq_const_of_zero _

/-- The face `δ 0 : ⦋0⦌ ⟶ ⦋1⦌` is the constant map at `1`. -/
theorem simplex_δ_zero_eq_const : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
  SimplexCategory.eq_const_of_zero _

variable {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N}
  {R : DGFrame k (oppositeCategory (scalarCategory k))} {r : ScalarFramePoint R}
  (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)

/-- **DG functors send closed maps to closed maps.** -/
theorem dgDifferential_dgMap_eq_zero {C D : Type*} [DGCategory k C] [DGCategory k D]
    (F : EnrichedFunctor (CategoryTheory.DGModelContracts.Cochains k) C D) {X Y : C}
    {f : DGHom k 0 X Y} (hf : dgDifferential k 0 f = 0) :
    dgDifferential k 0 (F.dgMap 0 f) = 0 := by
  rw [← EnrichedFunctor.dgMap_dgDifferential, hf, map_zero]

/-- **The interval image is closed.** The image of the interval arrow of a scalar frame under an
edge of the underived moduli space is a closed degree-zero map. -/
theorem dgDifferential_frameEdgeModuleImage (e : ((underivedModuliFunctor R P).obj A) _⦋1⦌) :
    dgDifferential k 0 (frameEdgeModuleImage I P A e) = 0 :=
  dgDifferential_dgMap_eq_zero _ (dgDifferential_dgMap_eq_zero e I.closed)

/-- The source of the interval image under a `1`-simplex is the vertex module of its face
`δ 1`. -/
theorem frameEdgeModuleImage_source_δ (e : ((underivedModuliFunctor R P).obj A) _⦋1⦌) :
    ((P.realization (ordinaryAlgebras.obj A)).obj (e.obj (frameEndpoint r 0))).obj =
      vertexModule r P A (((underivedModuliFunctor R P).obj A).δ 1 e) := by
  change _ = ((P.realization (ordinaryAlgebras.obj A)).obj
    (e.obj ((R.diagram.map (SimplexCategory.δ (1 : Fin 2))).obj r.point))).obj
  rw [simplex_δ_one_eq_const]
  rfl

/-- The target of the interval image under a `1`-simplex is the vertex module of its face
`δ 0`. -/
theorem frameEdgeModuleImage_target_δ (e : ((underivedModuliFunctor R P).obj A) _⦋1⦌) :
    ((P.realization (ordinaryAlgebras.obj A)).obj (e.obj (frameEndpoint r 1))).obj =
      vertexModule r P A (((underivedModuliFunctor R P).obj A).δ 0 e) := by
  change _ = ((P.realization (ordinaryAlgebras.obj A)).obj
    (e.obj ((R.diagram.map (SimplexCategory.δ (0 : Fin 2))).obj r.point))).obj
  rw [simplex_δ_zero_eq_const]
  rfl

/-- **Source of the interval image.** For an edge from `x` to `y` of the underived moduli space,
the source of the interval image is the vertex module of `x`. -/
theorem frameEdgeModuleImage_source {x y : ((underivedModuliFunctor R P).obj A) _⦋0⦌}
    (e : SSet.Edge x y) :
    ((P.realization (ordinaryAlgebras.obj A)).obj (e.edge.obj (frameEndpoint r 0))).obj =
      vertexModule r P A x :=
  (frameEdgeModuleImage_source_δ P A e.edge).trans (congrArg (vertexModule r P A) e.src_eq)

/-- **Target of the interval image.** For an edge from `x` to `y` of the underived moduli space,
the target of the interval image is the vertex module of `y`. -/
theorem frameEdgeModuleImage_target {x y : ((underivedModuliFunctor R P).obj A) _⦋0⦌}
    (e : SSet.Edge x y) :
    ((P.realization (ordinaryAlgebras.obj A)).obj (e.edge.obj (frameEndpoint r 1))).obj =
      vertexModule r P A y :=
  (frameEdgeModuleImage_target_δ P A e.edge).trans (congrArg (vertexModule r P A) e.tgt_eq)

end MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels

open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels

universe u

/-- Transport only the native endpoint equalities of every edge's actual interval image. -/
def classical_scalar_frame_edge_maps (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k) :
    ScalarFrameEdgeMaps I P A where
  map e := transportDGHom (frameEdgeModuleImage_source P A e) (frameEdgeModuleImage_target P A e)
    (frameEdgeModuleImage I P A e.edge)
  closed e := dgDifferential_transportDGHom _ _ _ (dgDifferential_frameEdgeModuleImage I P A e.edge)
  normalized _ := transportDGHom_heq _ _ _
