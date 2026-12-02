/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeQuiver

/-!
# Evaluation of free simplicial categories

For a simplicial quiver `Q` and a simplicially enriched category `C`, an interpretation assigns an
object of `C` to each vertex and a simplicial map to each generating Hom object. It extends to an
enriched functor by evaluating finite paths using identities and composition in `C`. Evaluation
commutes with simplicial operators.
-/

noncomputable section
universe u v
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialQuiver

variable {O : Type u} (Q : Data O) (C : Type v) [EnrichedCategory SSet.{u} C]

/-- For a simplicial quiver `Q` on `O` and a simplicially enriched category `C`, an assignment of
target objects and simplicial maps on all generating Hom objects. -/
structure Interpretation where
  /-- The target object assigned to each vertex of the simplicial quiver `Q`. -/
  obj : O → C
  /-- For vertices `x,y`, the simplicial map from `Q.Hom x y` to the Hom object between their
  assigned target objects. -/
  map (x y : O) : Q.Hom x y ⟶ obj x ⟶[SSet.{u}] obj y

variable {Q C}

/-- For an interpretation `I` of a simplicial quiver `Q` in `C`, the corresponding assignment on
the associated computad with singleton operator images. -/
def Interpretation.assignment (I : Interpretation Q C) :
    SSet.SimplicialComputad.Assignment (computad Q) (C := C) where
  obj := I.obj
  atom n {x y} a := (I.map x y).app n a
  operator {n m} f {x y} a := by
    change (I.obj x ⟶[SSet.{u}] I.obj y).map f ((I.map x y).app n a) =
      SSet.SimplicialComputad.evaluate I.obj m
        (fun {x y} a => (I.map x y).app m a)
        (SSet.SimplicialComputad.single ((Q.Hom x y).map f a))
    rw [SSet.SimplicialComputad.evaluate_single]
    exact congr($((I.map x y).naturality f) a).symm

/-- For an interpretation `I`, degree `n` and path from `x` to `y` in `Q`, its evaluation as a
degree-`n` simplex of the Hom object from `I.obj x` to `I.obj y`. -/
def Interpretation.evalPath (I : Interpretation Q C) (n : SimplexCategoryᵒᵖ) {x y : O}
    (p : Path Q n x y) : (I.obj x ⟶[SSet.{u}] I.obj y).obj n :=
  SSet.SimplicialComputad.evaluate I.obj n (I.assignment.atom n) (toNativePath Q n p)

/-- For an interpretation `I`, degree `n` and vertex `x`, the empty path evaluates to the
degree-`n` enriched identity at `I.obj x`. -/
theorem Interpretation.evalPath_nil (I : Interpretation Q C) (n : SimplexCategoryᵒᵖ) (x : O) :
    I.evalPath n (@Quiver.Path.nil O (quiverAt Q n) x) =
      (eId SSet.{u} (I.obj x)).app n PUnit.unit := rfl

/-- For an interpretation `I`, degree `n`, path `p : x ⟶ y` and generating arrow `a : y ⟶ z`,
evaluation of the path formed by appending `a` to `p` is the enriched composite of their
evaluations. -/
theorem Interpretation.evalPath_cons (I : Interpretation Q C) (n : SimplexCategoryᵒᵖ)
    {x y z : O} (p : Path Q n x y) (a : (Q.Hom y z).obj n) :
    I.evalPath n (@Quiver.Path.cons O (quiverAt Q n) x y z p a) =
      (eComp SSet.{u} (I.obj x) (I.obj y) (I.obj z)).app n
        (I.evalPath n p, (I.map y z).app n a) := rfl

/-- For an interpretation `I` and composable paths `p,q` in degree `n`, evaluation of their
concatenation is the degree-`n` enriched composite of their evaluations. -/
theorem Interpretation.evalPath_comp (I : Interpretation Q C) (n : SimplexCategoryᵒᵖ)
    {x y z : O} (p : Path Q n x y) (q : Path Q n y z) :
    I.evalPath n (@Quiver.Path.comp O (quiverAt Q n) x y z p q) =
      (eComp SSet.{u} (I.obj x) (I.obj y) (I.obj z)).app n (I.evalPath n p, I.evalPath n q) := by
  change SSet.SimplicialComputad.evaluate I.obj n (I.assignment.atom n)
    (toNativePath Q n (@Quiver.Path.comp O (quiverAt Q n) x y z p q)) = _
  rw [toNativePath_comp]
  exact SSet.SimplicialComputad.evaluate_comp I.obj n (I.assignment.atom n)
    (toNativePath Q n p) (toNativePath Q n q)

/-- For an interpretation `I`, simplex operator `f : n ⟶ m` and path `p` from `x` to `y`,
evaluation of `mapPath Q f p` equals the target Hom operator applied to `I.evalPath n p`. -/
theorem Interpretation.evalPath_naturality (I : Interpretation Q C)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) {x y : O} (p : Path Q n x y) :
    I.evalPath m (mapPath Q f p) =
      (I.obj x ⟶[SSet.{u}] I.obj y).map f (I.evalPath n p) := by
  change SSet.SimplicialComputad.evaluate I.obj m (I.assignment.atom m)
    (toNativePath Q m (mapPath Q f p)) = _
  rw [toNativePath_map]
  exact (I.assignment.map_natural (computad Q) f (toNativePath Q n p)).symm

/-- For an interpretation `I` and vertices `x,y`, the simplicial map from the free Hom object to
the target Hom object that evaluates finite paths. -/
def Interpretation.evalHom (I : Interpretation Q C) (x y : O) :
    freeHom Q x y ⟶ I.obj x ⟶[SSet.{u}] I.obj y where
  app n := ↾fun p => I.evalPath n p
  naturality n m f := by
    ext p
    exact I.evalPath_naturality f p

/-- For an interpretation `I` of `Q` in `C`, its enriched extension from the free simplicial
category on `Q` to `C`. -/
def Interpretation.extend (I : Interpretation Q C) :
    letI := freeEnrichment Q
    EnrichedFunctor SSet.{u} O C := by
  letI := freeEnrichment Q
  exact EnrichedFunctor.comp SSet.{u} (toComputad Q) (I.assignment.toFunctor (computad Q))

/-- For an interpretation `I` and vertices `x,y`, the generating map followed by path evaluation
equals `I.map x y`. -/
theorem Interpretation.generator_eval (I : Interpretation Q C) (x y : O) :
    generator Q x y ≫ I.evalHom x y = I.map x y := by
  ext n a
  exact SSet.SimplicialComputad.evaluate_single I.obj n (I.assignment.atom n) a

/-- For an assignment on the computad associated to a simplicial quiver `Q`, the interpretation of
`Q` obtained by restricting to its generating simplicial Hom objects. -/
def interpretationOfAssignment (d : SSet.SimplicialComputad.Assignment (computad Q) (C := C)) :
    Interpretation Q C where
  obj := d.obj
  map x y :=
    { app n := ↾d.atom n
      naturality := by
        intro n m f
        ext a
        exact ((d.operator f a).trans
          (SSet.SimplicialComputad.evaluate_single d.obj m (d.atom m)
            ((Q.Hom x y).map f a))).symm }

/-- For a simplicial quiver `Q` and simplicially enriched category `C`, assignments on the
associated computad correspond bijectively to interpretations of `Q` in `C`. -/
def assignmentEquiv :
    SSet.SimplicialComputad.Assignment (computad Q) (C := C) ≃ Interpretation Q C where
  toFun := interpretationOfAssignment
  invFun := Interpretation.assignment
  left_inv d := by
    apply SSet.SimplicialComputad.Assignment.ext
    · rfl
    · apply heq_of_eq
      funext n x y a
      rfl
  right_inv I := by
    cases I
    rfl

end CategoryTheory.SimplicialQuiver
