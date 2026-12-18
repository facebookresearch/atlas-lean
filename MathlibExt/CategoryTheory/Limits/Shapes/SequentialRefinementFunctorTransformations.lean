/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementAdditiveFunctor

/-!
# Arbitrary functor transformations preserve the actual refinement squares

The native product and actual chosen-limit comparisons are natural under an
arbitrary functor transformation. Applying the actual finite-homotopy
coefficient square then retains its sign and two-stage refinement triangle.
No transformation is assumed invertible, additive as a morphism, monic or epic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    {F G K : C ⥤ D}

/-- **Native product comparison is natural under an arbitrary functor transformation.**
For $\theta:F\Rightarrow G$ and $A:\mathbb N^{\mathrm{op}}\to C$,
$\theta_{P_A};\beta_G^A=\beta_F^A;P(A\theta)$.
The original category and morphism universes are independent; neither functor
nor transformation is assumed to preserve countable products.

Source: derived here.
-/
@[reassoc]
theorem piComparison_transformation (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    θ.app (sequentialProduct A) ≫ piComparison G (fun n : ℕ => A.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerLeft A θ) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, sequentialProductMap_π,
    piComparison_comp_π_assoc, Functor.whiskerLeft_app]
  exact (θ.naturality (Pi.π (fun n : ℕ => A.obj (op n)) n)).symm

/-- **Functor-transformation product squares retain their original composition order.**
For $\theta:F\Rightarrow G$, $\eta:G\Rightarrow K$ and the tower $A$,
$\theta_{P_A};\eta_{P_A};\beta_K^A
=\beta_F^A;P(A\theta);P(A\eta)$.
No commutativity or invertibility of either transformation is assumed.

Source: derived here.
-/
@[reassoc]
theorem piComparison_transformation_comp (θ : F ⟶ G) (η : G ⟶ K) (A : ℕᵒᵖ ⥤ C) :
    θ.app (sequentialProduct A) ≫ η.app (sequentialProduct A) ≫
        piComparison K (fun n : ℕ => A.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerLeft A θ) ≫
          sequentialProductMap (Functor.whiskerLeft A η) := by
  rw [piComparison_transformation η A, ← Category.assoc,
    piComparison_transformation θ A, Category.assoc]

/-- **Functor transformations retain the actual signed refinement homotopy.**
For $\theta:F\Rightarrow G$, $A$ and monotone $r\le s$,
$\theta_{P_A};\beta_G^A;H^{AG}_{s,r}
=\beta_F^A;H^{AF}_{s,r};P(r^*(A\theta))$.
The finite signed maps are the actual original maps of the two image towers.
No additivity or invertibility premise on $\theta$ is introduced.

Source: derived here.
-/
@[reassoc]
theorem piComparison_transformation_homotopy (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C)
    (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    θ.app (sequentialProduct A) ≫ piComparison G (fun n : ℕ => A.obj (op n)) ≫
      refinementHomotopy (A ⋙ G) r s hr hs h =
    piComparison F (fun n : ℕ => A.obj (op n)) ≫
      refinementHomotopy (A ⋙ F) r s hr hs h ≫
        sequentialProductMap (Functor.whiskerLeft hr.functor.op (Functor.whiskerLeft A θ)) := by
  rw [← Category.assoc, piComparison_transformation θ A, Category.assoc,
    refinementHomotopy_naturality]

/-- **Functor transformations retain the two-stage actual homotopy triangle.**
For $\theta:F\Rightarrow G$, tower $A$ and monotone $r\le s\le t$,
$\theta_{P_A};\beta_G^A;(H^{AG}_{s,r}+H^{AG}_{t,s};P\beta^{AG}_{s,r})$
equals $\beta_F^A;(H^{AF}_{s,r}+H^{AF}_{t,s};P\beta^{AF}_{s,r});P(r^*(A\theta))$.
Both transported triangles are the proved finite homotopy decompositions.

Source: derived here.
-/
@[reassoc]
theorem piComparison_transformation_triangle (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C)
    (r s t : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    θ.app (sequentialProduct A) ≫ piComparison G (fun n : ℕ => A.obj (op n)) ≫
      (refinementHomotopy (A ⋙ G) r s hr hs hrs +
        refinementHomotopy (A ⋙ G) s t hs ht hst ≫
          sequentialProductMap (towerRefinement (A ⋙ G) r s hr hs hrs)) =
    piComparison F (fun n : ℕ => A.obj (op n)) ≫
      (refinementHomotopy (A ⋙ F) r s hr hs hrs +
        refinementHomotopy (A ⋙ F) s t hs ht hst ≫
          sequentialProductMap (towerRefinement (A ⋙ F) r s hr hs hrs)) ≫
      sequentialProductMap (Functor.whiskerLeft hr.functor.op (Functor.whiskerLeft A θ)) := by
  rw [← refinementHomotopy_triangle (A ⋙ G) r s t hr hs ht hrs hst,
    piComparison_transformation_homotopy,
    refinementHomotopy_triangle (A ⋙ F) r s t hr hs ht hrs hst]

/-- **The actual chosen-limit comparison is natural under a functor transformation.**
For $\theta:F\Rightarrow G$, tower $A$ and the displayed original limits,
$\theta_{\lim A};\operatorname{post}_G^A
=\operatorname{post}_F^A;\lim(A\theta)$.
Only existence of these actual limits is required; no limit-preservation
or transformation-invertibility hypothesis is assumed.

Source: derived here.
-/
@[reassoc]
theorem limitPost_transformation (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)] :
    θ.app (limit A) ≫ limit.post A G =
      limit.post A F ≫ limMap (Functor.whiskerLeft A θ) := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, limit.post_π, limMap_π, limit.post_π_assoc,
    Functor.whiskerLeft_app]
  exact (θ.naturality (limit.π A n)).symm

/-- **Chosen-limit transformation squares retain actual composition order.**
For $\theta:F\Rightarrow G$, $\eta:G\Rightarrow K$, tower $A$ and the displayed limits,
$\theta_{\lim A};\eta_{\lim A};\operatorname{post}_K^A$
equals $\operatorname{post}_F^A;\lim(A\theta);\lim(A\eta)$.
No transformation is required invertible or either functor required exact.

Source: derived here.
-/
@[reassoc]
theorem limitPost_transformation_comp (θ : F ⟶ G) (η : G ⟶ K) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)] [HasLimit (A ⋙ K)] :
    θ.app (limit A) ≫ η.app (limit A) ≫ limit.post A K =
      limit.post A F ≫ limMap (Functor.whiskerLeft A θ) ≫ limMap (Functor.whiskerLeft A η) := by
  rw [limitPost_transformation η A, ← Category.assoc,
    limitPost_transformation θ A, Category.assoc]

end CategoryTheory.Limits.SequentialSubsequence
