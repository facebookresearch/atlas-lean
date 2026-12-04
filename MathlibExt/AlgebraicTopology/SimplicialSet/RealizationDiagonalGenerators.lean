/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.RealizationTensorDiagonal
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Native generator pairs for the diagonal realization comparison

For bisimplicial sets with the native cartesian scalar action, a pair of generators evaluated
at a simplex `m` can be lifted using that same simplex `m` in both diagram degrees. Each
weight map is moved to its own coefficient by the original coend relation. The resulting
representative maps to the original pair by the checked diagonal comparison. No assertion
about arbitrary represented weights, an inverse on the quotient, or weak equivalence is made.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w

open CategoryTheory Limits Opposite MonoidalCategory

namespace SSet.RealizationDiagonalGenerators

/-- The original represented scalar tensor for `SSet` uses the identity weight carrier. -/
abbrev scalar : SSet.{w} ⥤ SSet.{w} ⥤ SSet.{w} := (𝟭 _) ⋙ tensoringLeft _

/-- The original standard-simplex tensor coend in native simplicial sets. -/
abbrev realization : SimplicialObject SSet.{w} ⥤ SSet.{w} :=
  TensorCoend.functor scalar.{w}.flip stdSimplex

/-- The actual generator indexed by `i`, evaluated at `m` on its weight and coefficient. -/
def generator (X : SimplicialObject SSet.{w}) {m i : SimplexCategory}
    (u : m ⟶ i) (x : (X.obj (op i)).obj (op m)) : (realization.obj X).obj (op m) :=
  (coend.ι ((TensorCoend.diagram scalar.flip stdSimplex).obj X) i).app (op m)
    ⟨stdSimplex.objEquiv.symm u, x⟩

/-- By the original coend relation, slide a weight into the coefficient at the evaluation degree. -/
theorem generator_slide (X : SimplicialObject SSet.{w}) {m i : SimplexCategory}
    (u : m ⟶ i) (x : (X.obj (op i)).obj (op m)) :
    generator X u x = generator X (𝟙 m) ((X.map u.op).app (op m) x) := by
  let F := (TensorCoend.diagram scalar.{w}.flip stdSimplex).obj X
  have h := NatTrans.congr_app (coend.condition F u) (op m)
  have h' := ConcreteCategory.congr_hom h
    (⟨stdSimplex.objEquiv.symm (𝟙 m), x⟩ : ((F.obj (op i)).obj m).obj (op m))
  change generator X (𝟙 m) ((X.map u.op).app (op m) x) =
    (coend.ι F i).app (op m)
      ⟨(stdSimplex.map u).app (op m) (stdSimplex.objEquiv.symm (𝟙 m)), x⟩ at h'
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp] at h'
  exact h'.symm

/-- The already-constructed forward comparison, with the actual cartesian weight diagonal. -/
abbrev comparison (X Y : SimplicialObject SSet.{w}) :
    realization.obj (X ⊗ Y) ⟶ realization.obj X ⊗ realization.obj Y :=
  HomotopicalAlgebra.RealizationTensorDiagonal.comparison (Iso.refl scalar.{w})
    (HomotopicalAlgebra.RealizationTensorDiagonal.cartesianWeightDiagonal (𝟭 SSet.{w})) X Y

/-- The checked comparison on a generator at the evaluation degree is the pair of generators. -/
theorem comparison_identity_generator (X Y : SimplicialObject SSet.{w}) (m : SimplexCategory)
    (x : (X.obj (op m)).obj (op m)) (y : (Y.obj (op m)).obj (op m)) :
    (comparison X Y).app (op m) (generator (X ⊗ Y) (𝟙 m) ⟨x, y⟩) =
      ⟨generator X (𝟙 m) x, generator Y (𝟙 m) y⟩ := by
  let e := Iso.refl scalar.{w}
  let δ := HomotopicalAlgebra.RealizationTensorDiagonal.cartesianWeightDiagonal (𝟭 SSet.{w})
  have h := NatTrans.congr_app
    (HomotopicalAlgebra.RealizationTensorDiagonal.comparison_ι e δ X Y m) (op m)
  exact ConcreteCategory.congr_hom h
    ⟨stdSimplex.objEquiv.symm (𝟙 m), ⟨x, y⟩⟩

/-- Both original coend generators lift together at `m`, even when their indices differ. -/
theorem comparison_lifts_generator_pair (X Y : SimplicialObject SSet.{w})
    {m i j : SimplexCategory} (u : m ⟶ i) (v : m ⟶ j)
    (x : (X.obj (op i)).obj (op m)) (y : (Y.obj (op j)).obj (op m)) :
    (comparison X Y).app (op m)
        (generator (X ⊗ Y) (𝟙 m) ⟨(X.map u.op).app (op m) x, (Y.map v.op).app (op m) y⟩) =
      ⟨generator X u x, generator Y v y⟩ := by
  rw [comparison_identity_generator, generator_slide X u x, generator_slide Y v y]

end SSet.RealizationDiagonalGenerators
