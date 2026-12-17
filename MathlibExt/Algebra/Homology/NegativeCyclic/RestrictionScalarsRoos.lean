/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Native restriction of scalars and the original sequential Roos cokernel

For a ring homomorphism $\sigma:R\to S$ and an actual inverse diagram
$A$ of $S$-modules, restriction of scalars preserves its original product
and cokernel. The native product comparison intertwines the original
identity-minus-bond difference on $A$ with that on
$\operatorname{Res}_\sigma A$.

The actual product and cokernel comparisons therefore give a canonical
isomorphism between the restricted-tower Roos cokernel and restriction of
the original Roos cokernel. Its projection equation retains the original
product, bonds, signs, and native quotient maps. No expected transport
isomorphism or derived-limit vanishing is an input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe uR uS v

namespace CochainComplex.NegativeCyclic

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable (σ : R →+* S) (A B : ℕᵒᵖ ⥤ ModuleCat.{v} S)

local notation "F" => ModuleCat.restrictScalars σ
local notation "AR" => A ⋙ F
local notation "BR" => B ⋙ F

/-- **Actual native product comparison for restriction of scalars.**

The native comparison identifies $\operatorname{Res}_\sigma(\prod_iA_i)$
with $\prod_i\operatorname{Res}_\sigma A_i$. Native restriction preserves
the product; no product comparison is assumed.

Source: derived here. -/
def restrictionSequentialProductIso : F.obj (sequentialProduct A) ≅ sequentialProduct AR :=
  letI : PreservesLimit (Discrete.functor (fun i : ℕ => A.obj (op i))) F := by infer_instance
  PreservesProduct.iso F (fun i : ℕ => A.obj (op i))

/-- **Original product projection equation of the native restriction comparison.**

The actual product comparison followed by original projection $i$ is the
restricted original projection $\operatorname{Res}_\sigma(\pi_i)$.

Source: derived here. -/
@[reassoc]
theorem restrictionSequentialProductIso_hom_π (i : ℕ) :
    (restrictionSequentialProductIso σ A).hom ≫
        Pi.π (fun i : ℕ => AR.obj (op i)) i =
      F.map (Pi.π (fun i : ℕ => A.obj (op i)) i) := by
  simp only [restrictionSequentialProductIso, PreservesProduct.iso_hom,
    piComparison_comp_π]

/-- **Original inverse product projection equation.**

The inverse native product comparison followed by the restricted original
projection is the original projection of the restricted diagram.

Source: derived here. -/
@[reassoc]
theorem restrictionSequentialProductIso_inv_π (i : ℕ) :
    (restrictionSequentialProductIso σ A).inv ≫
        F.map (Pi.π (fun i : ℕ => A.obj (op i)) i) =
      Pi.π (fun i : ℕ => AR.obj (op i)) i := by
  rw [← restrictionSequentialProductIso_hom_π σ A i, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- **Actual restriction comparison preserves the original Roos difference.**

The native product comparison intertwines the actual differences:
$D_{\operatorname{Res}A}\circ e=e\circ\operatorname{Res}(D_A)$.
The proof checks every original projection and uses the native additive
restriction functor, preserving the identity-minus-bond sign.

Source: derived here. -/
@[reassoc]
theorem restrictionSequentialProductIso_difference :
    (restrictionSequentialProductIso σ A).hom ≫ sequentialDifference AR =
      F.map (sequentialDifference A) ≫ (restrictionSequentialProductIso σ A).hom := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    restrictionSequentialProductIso_hom_π, restrictionSequentialProductIso_hom_π_assoc,
    Functor.comp_map, ← F.map_comp, ← F.map_sub]
  rw [sequentialDifference_π]

/-- **Actual inverse difference square for the native restriction comparison.**

The inverse product comparison satisfies
$e^{-1}\circ D_{\operatorname{Res}A}=\operatorname{Res}(D_A)\circ e^{-1}$.
This is obtained from the actual forward difference equation.

Source: derived here. -/
theorem restrictionSequentialProductIso_inv_difference :
    sequentialDifference AR ≫ (restrictionSequentialProductIso σ A).inv =
      (restrictionSequentialProductIso σ A).inv ≫ F.map (sequentialDifference A) := by
  have h := congrArg (fun f =>
      (restrictionSequentialProductIso σ A).inv ≫ f ≫
        (restrictionSequentialProductIso σ A).inv)
    (restrictionSequentialProductIso_difference σ A)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h

/-- **Actual original sequential Roos transport isomorphism under restriction.**

The native restricted-tower Roos cokernel is isomorphic to restriction of
the original cokernel. The construction uses the actual inverse product
square and the native preserved-cokernel comparison.

Source: derived here. -/
def restrictionSequentialLimOneIso : sequentialLimOne AR ≅ F.obj (sequentialLimOne A) :=
  letI : PreservesColimit (parallelPair (sequentialDifference A) 0) F := by infer_instance
  cokernel.mapIso (sequentialDifference AR) (F.map (sequentialDifference A))
      (restrictionSequentialProductIso σ A).symm
      (restrictionSequentialProductIso σ A).symm
      (restrictionSequentialProductIso_inv_difference σ A) ≪≫
    (PreservesCokernel.iso F (sequentialDifference A)).symm

/-- **Original native Roos projection equation of the restriction transport.**

The actual transport satisfies
$c\circ q_{\operatorname{Res}A}=\operatorname{Res}(q_A)\circ e^{-1}$.
Both sides retain the original native quotient projections and product
comparison, rather than an assumed identification of their classes.

Source: derived here. -/
@[reassoc]
theorem restrictionSequentialLimOneIso_π :
    sequentialLimOneπ AR ≫ (restrictionSequentialLimOneIso σ A).hom =
      (restrictionSequentialProductIso σ A).inv ≫ F.map (sequentialLimOneπ A) := by
  letI : PreservesColimit (parallelPair (sequentialDifference A) 0) F := by infer_instance
  have hπ := congrArg (fun f => f ≫ (PreservesCokernel.iso F (sequentialDifference A)).inv)
    (PreservesCokernel.π_iso_hom F (sequentialDifference A))
  have hπ' : cokernel.π (F.map (sequentialDifference A)) ≫
      (PreservesCokernel.iso F (sequentialDifference A)).inv = F.map (sequentialLimOneπ A) := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hπ.symm
  simp only [restrictionSequentialLimOneIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc_assoc, hπ']

/-- **Actual native product comparison naturality for original diagram maps.**

For an original diagram morphism $\alpha:A\to B$, the native product
comparisons commute with its restricted and original product maps.
The square is verified on the same original row projections.

Source: derived here. -/
@[reassoc]
theorem restrictionSequentialProductIso_naturality (α : A ⟶ B) :
    (restrictionSequentialProductIso σ A).hom ≫
        sequentialProductMap (whiskerRight α F) =
      F.map (sequentialProductMap α) ≫ (restrictionSequentialProductIso σ B).hom := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, sequentialProductMap_π, sequentialProductMap_π_assoc,
    restrictionSequentialProductIso_hom_π, restrictionSequentialProductIso_hom_π_assoc,
    whiskerRight_app, ← F.map_comp]
  rw [sequentialProductMap_π]

/-- **Actual inverse product comparison naturality.**

The inverse product comparison commutes with the original product map
and its restriction, retaining the same original diagram morphism.

Source: derived here. -/
theorem restrictionSequentialProductIso_inv_naturality (α : A ⟶ B) :
    (restrictionSequentialProductIso σ A).inv ≫ F.map (sequentialProductMap α) =
      sequentialProductMap (whiskerRight α F) ≫ (restrictionSequentialProductIso σ B).inv := by
  have h := congrArg (fun f => (restrictionSequentialProductIso σ A).inv ≫ f ≫
      (restrictionSequentialProductIso σ B).inv)
    (restrictionSequentialProductIso_naturality σ A B α)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

/-- **Actual native Roos restriction transport naturality.**

The original native Roos transport commutes with every original diagram
morphism. Its proof uses the actual original cokernel projection and
inverse product square, preserving the same class maps.

Source: derived here. -/
theorem restrictionSequentialLimOneIso_naturality (α : A ⟶ B) :
    (restrictionSequentialLimOneIso σ A).hom ≫ F.map (sequentialLimOneMap α) =
      sequentialLimOneMap (whiskerRight α F) ≫ (restrictionSequentialLimOneIso σ B).hom := by
  apply (cancel_epi (sequentialLimOneπ AR)).1
  rw [← Category.assoc, restrictionSequentialLimOneIso_π, Category.assoc,
    ← F.map_comp, sequentialLimOneπ_comp_map,
    F.map_comp, ← Category.assoc, restrictionSequentialProductIso_inv_naturality]
  rw [Category.assoc, ← restrictionSequentialLimOneIso_π,
    ← Category.assoc, sequentialLimOneπ_comp_map]

end CochainComplex.NegativeCyclic
