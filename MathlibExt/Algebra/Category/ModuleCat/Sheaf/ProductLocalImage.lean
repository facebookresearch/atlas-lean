/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Local image sieves for products of sheaf-module maps

A restriction of a section of a product is in the image of the product map exactly when
all its projected restrictions are in the respective images. Evaluation of the native
product allows the chosen local preimages to be assembled at the same stage. For a finite
index type, the resulting intersection of sieves is covering exactly when each sieve is.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace SheafOfModules

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  {ι : Type w}

private abbrev sectionTypes (U : Cᵒᵖ) : SheafOfModules.{w} R ⥤ Type w :=
  evaluation R U ⋙ CategoryTheory.forget _

/-- The sections of the native sheaf-module product are the tuple of sections at that stage. -/
def productSectionsIso (M : ι → SheafOfModules.{w} R) (U : Cᵒᵖ) :
    ↥((∏ᶜ M).val.obj U) ≅ (∀ i, ↥((M i).val.obj U)) :=
  PreservesProduct.iso (sectionTypes R U) M ≪≫ Types.productIso _

/-- The section comparison reads the evaluated native product projection. -/
theorem productSectionsIso_hom_apply (M : ι → SheafOfModules.{w} R) (U : Cᵒᵖ)
    (s : (∏ᶜ M).val.obj U) (i : ι) :
    (productSectionsIso R M U).hom s i = (Limits.Pi.π M i).val.app U s := by
  change (Types.productIso _).hom ((PreservesProduct.iso (sectionTypes R U) M).hom s) i = _
  rw [Types.productIso_hom_comp_eval_apply, PreservesProduct.iso_hom]
  exact ConcreteCategory.congr_hom (piComparison_comp_π (sectionTypes R U) M i) s

variable {M N : ι → SheafOfModules.{w} R} (f : ∀ i, M i ⟶ N i)

local notation "sieve[" P ";" g ";" B ";" X ";" s "]" =>
  Presheaf.imageSieve (G := PresheafOfModules.presheaf (SheafOfModules.val B))
    (CategoryTheory.Functor.map (PresheafOfModules.toPresheaf P) (SheafOfModules.Hom.val g))
    (U := X) s

private theorem project_map (V : Cᵒᵖ) (t : (∏ᶜ M).val.obj V) (i : ι) :
    (Limits.Pi.π N i).val.app V ((Limits.Pi.map f).val.app V t) =
      (f i).val.app V ((Limits.Pi.π M i).val.app V t) :=
  congrArg (fun g : (∏ᶜ M) ⟶ N i ↦ g.val.app V t) (Limits.Pi.map_π f i)

/-- Assemble the native local preimages of the projected section on a common arrow. -/
@[expose] def productLocalPreimage {U V : C} (s : (∏ᶜ N).val.obj (op U)) (a : V ⟶ U)
    (h : ∀ i, sieve[R.obj;f i;N i;U;(Limits.Pi.π N i).val.app (op U) s] a) :
    (∏ᶜ M).val.obj (op V) :=
  (productSectionsIso R M (op V)).inv fun i ↦ (h i).choose

/-- The assembled preimage is a local preimage for the actual product map. -/
theorem app_productLocalPreimage {U V : C} (s : (∏ᶜ N).val.obj (op U)) (a : V ⟶ U)
    (h : ∀ i, sieve[R.obj;f i;N i;U;(Limits.Pi.π N i).val.app (op U) s] a) :
    (Limits.Pi.map f).val.app (op V) (productLocalPreimage R f s a h) = (∏ᶜ N).val.map a.op s := by
  let t : ∀ i, ↥((M i).val.obj (op V)) := fun i ↦ (h i).choose
  let e := productSectionsIso R M (op V)
  let e' := productSectionsIso R N (op V)
  have ht (i : ι) : (Limits.Pi.π M i).val.app (op V) (e.inv t) = t i :=
    (productSectionsIso_hom_apply R M (op V) (e.inv t) i).symm.trans
      (congrFun (e.toEquiv.apply_symm_apply t) i)
  let y : (∏ᶜ N).val.obj (op V) := (∏ᶜ N).val.map a.op s
  apply e'.toEquiv.injective
  funext i
  let yi : (N i).val.obj (op V) := (N i).val.map a.op ((Limits.Pi.π N i).val.app (op U) s)
  have hl : (f i).val.app (op V) (t i) = yi := (h i).choose_spec
  have hr : yi = (Limits.Pi.π N i).val.app (op V) y :=
    (PresheafOfModules.naturality_apply (Limits.Pi.π N i).val a.op s).symm
  calc
    _ = (Limits.Pi.π N i).val.app (op V) ((Limits.Pi.map f).val.app (op V) (e.inv t)) :=
      productSectionsIso_hom_apply R N (op V) _ i
    _ = (f i).val.app (op V) ((Limits.Pi.π M i).val.app (op V) (e.inv t)) :=
      project_map R f (op V) (e.inv t) i
    _ = (f i).val.app (op V) (t i) := congrArg ((f i).val.app (op V)) (ht i)
    _ = yi := hl
    _ = (Limits.Pi.π N i).val.app (op V) y := hr
    _ = _ := (productSectionsIso_hom_apply R N (op V) y i).symm

/-- The actual image sieve on a product section is the intersection of the image sieves
on its evaluated projections. This identity already holds without finiteness. -/
theorem imageSieve_product {U : C} (s : (∏ᶜ N).val.obj (op U)) :
    sieve[R.obj;Limits.Pi.map f;∏ᶜ N;U;s] =
      ⨅ i, sieve[R.obj;f i;N i;U;(Limits.Pi.π N i).val.app (op U) s] := by
  apply Sieve.ext
  intro V a
  change (∃ t, (Limits.Pi.map f).val.app (op V) t = (∏ᶜ N).val.map a.op s) ↔
    sInf (Set.range fun i ↦ sieve[R.obj;f i;N i;U;(Limits.Pi.π N i).val.app (op U) s]) a
  rw [Sieve.sInf_apply]
  constructor
  · rintro ⟨t, ht⟩ _ ⟨i, rfl⟩
    refine ⟨(Limits.Pi.π M i).val.app (op V) t, ?_⟩
    change (f i).val.app (op V) ((Limits.Pi.π M i).val.app (op V) t) = _
    rw [← project_map R f, ht]
    exact PresheafOfModules.naturality_apply (Limits.Pi.π N i).val a.op s
  · intro h
    let H (i : ι) := h _ (Set.mem_range_self i)
    exact ⟨productLocalPreimage R f s a H, app_productLocalPreimage R f s a H⟩

/-- For a finite family, the product image sieve covers exactly when every projected image
sieve covers. The empty intersection is the maximal sieve. -/
theorem imageSieve_product_covering_iff [Finite ι] {U : C} (s : (∏ᶜ N).val.obj (op U)) :
    sieve[R.obj;Limits.Pi.map f;∏ᶜ N;U;s] ∈ J U ↔
      ∀ i, sieve[R.obj;f i;N i;U;(Limits.Pi.π N i).val.app (op U) s] ∈ J U := by
  classical
  let S (i : ι) := sieve[R.obj;f i;N i;U;(Limits.Pi.π N i).val.app (op U) s]
  rw [imageSieve_product R f]
  change (⨅ i, S i) ∈ J U ↔ ∀ i, S i ∈ J U
  constructor
  · intro h i
    exact J.superset_covering (iInf_le S i) h
  · intro h
    let _ := Fintype.ofFinite ι
    have hfin (t : Finset ι) : t.inf S ∈ J U := by
      induction t using Finset.induction_on with
      | empty => exact J.top_mem U
      | insert i t hi ht =>
        rw [Finset.inf_insert]
        exact J.intersection_covering (h i) ht
    exact J.superset_covering
      (le_iInf fun i ↦ Finset.inf_le (Finset.mem_univ i)) (hfin Finset.univ)

end SheafOfModules
