/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Relative coordinates for components of indexed products of regular sheaves

Fix an index `i₀` of a family of copies of the regular sheaf on the trivial
one-object group site. The native components of their product identify with
families whose `i₀` coordinate is `1`. The representative `x` is sent to the
family `i ↦ x i * (x i₀)⁻¹`; this is unchanged under simultaneous right translation.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf.RegularIndexedProduct

universe u

variable (G I : Type u) [Group G]

local notation "J" => (⊥ : GrothendieckTopology (SingleObj G))
local notation "R" => (RegularSquare.regular G)
local notation "star" => op (SingleObj.star G)

-- A maximal sieve's arrow category contains its terminal identity arrow.
local instance : (J).IsLocallyConnectedSite where
  isConnected_of_mem {X} S hS := by
    obtain rfl := GrothendieckTopology.bot_covering.mp hS
    let t := (⊤ : Sieve X).arrows.categoryMk (𝟙 X) (by trivial)
    apply isConnected_of_isTerminal _ (x := t)
    refine IsTerminal.ofUniqueHom (fun a ↦ ObjectProperty.homMk
      (Over.homMk a.obj.hom (Category.comp_id _))) (fun a f ↦ ?_)
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact (Category.comp_id f.hom.left).symm.trans (Over.w f.hom)

/-- The `I`-indexed pointwise product of regular representables, with simultaneous right action. -/
def familySheaf : Sheaf J (Type u) :=
  ⟨{ obj := fun _ ↦ I → G
     map := fun f ↦ ↾fun x i ↦ x i * f.unop
     map_id := by intros; ext x i; simp [SingleObj.id_as_one]
     map_comp := by intros; ext x i; simp [SingleObj.comp_as_mul, mul_assoc] },
    Presheaf.isSheaf_bot _⟩

variable {I}

/-- Restriction to the `i`th factor of the pointwise product. -/
def projection (i : I) : familySheaf G I ⟶ R :=
  ⟨{ app := fun _ ↦ ↾fun x ↦ x i, naturality := by intros; rfl }⟩

/-- The coordinate projections form a limiting fan of regular sheaves. -/
def familyIsProduct : IsLimit (Fan.mk (familySheaf G I) (projection G)) := by
  let paired (s : Fan (fun _ : I ↦ R)) : s.pt.obj ⟶ (familySheaf G I).obj :=
    { app := fun X ↦ ↾fun x i ↦ (s.proj i).hom.app X x
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro x
        funext i
        change (s.proj i).hom.app Y (s.pt.obj.map f x) =
          (R).obj.map f ((s.proj i).hom.app X x)
        exact ConcreteCategory.congr_hom ((s.proj i).hom.naturality f) x }
  refine Fan.IsLimit.mk _ (fun s ↦ ⟨paired s⟩) ?_ ?_
  · intro s i
    apply Sheaf.hom_ext
    ext X x
    rfl
  · intro s m hm
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact congrArg (fun f : s.pt ⟶ R ↦ f.hom.app X x) (hm i)

/-- The orbit coordinates are families with the chosen coordinate normalized to `1`. -/
abbrev Normalized (i₀ : I) := {x : I → G // x i₀ = 1}

/-- Normalization multiplies all coordinates on the right by the inverse of the chosen one. -/
def normalize (i₀ : I) (x : I → G) : Normalized G i₀ :=
  ⟨fun i ↦ x i * (x i₀)⁻¹, mul_inv_cancel _⟩

/-- The cocone of relative coordinates on the actual product sheaf. -/
def relativeCocone (i₀ : I) : Cocone (familySheaf G I).obj where
  pt := Normalized G i₀
  ι :=
    { app := fun _ ↦ ↾normalize G i₀
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        funext i
        change (x i * f.unop) * (x i₀ * f.unop)⁻¹ = x i * (x i₀)⁻¹
        simp [mul_inv_rev, mul_assoc] }

/-- Native components of the regular indexed product are the normalized families.
The inverse uses the colimit generator of the family itself. -/
def componentsEquiv (i₀ : I) : (π₀.{0, u, u} J).obj (familySheaf G I) ≃ Normalized G i₀ where
  toFun := colimit.desc _ (relativeCocone G i₀)
  invFun x := colimit.ι (familySheaf G I).obj star x.val
  right_inv x := by
    have h : colimit.desc (familySheaf G I).obj (relativeCocone G i₀)
        (colimit.ι (familySheaf G I).obj star x.val) = normalize G i₀ x.val :=
      ConcreteCategory.congr_hom (colimit.ι_desc (relativeCocone G i₀) star) x.val
    refine h.trans (Subtype.ext (funext fun i ↦ ?_))
    change x.val i * (x.val i₀)⁻¹ = x.val i
    rw [x.property, inv_one, mul_one]
  left_inv c := by
    obtain ⟨j, x, rfl⟩ := Types.jointly_surjective' (F := (familySheaf G I).obj) c
    have hj : j = star := Subsingleton.elim _ _
    subst j
    change I → G at x
    have h : colimit.desc (familySheaf G I).obj (relativeCocone G i₀)
        (colimit.ι (familySheaf G I).obj star x) = normalize G i₀ x :=
      ConcreteCategory.congr_hom (colimit.ι_desc (relativeCocone G i₀) star) x
    let f : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from (x i₀)⁻¹).op
    exact (congrArg (fun y : Normalized G i₀ ↦ colimit.ι (familySheaf G I).obj star y.val) h).trans
      (ConcreteCategory.congr_hom (colimit.w (familySheaf G I).obj f) x)

/-- On a native colimit generator the equivalence reads the literal relative family. -/
theorem componentsEquiv_ι (i₀ : I) (x : I → G) :
    componentsEquiv G i₀ (colimit.ι (familySheaf G I).obj star x) = normalize G i₀ x :=
  ConcreteCategory.congr_hom (colimit.ι_desc (relativeCocone G i₀) star) x

/-- The inverse is the native component of the normalized representative. -/
theorem componentsEquiv_symm_apply (i₀ : I) (x : Normalized G i₀) :
    (componentsEquiv G i₀).symm x = colimit.ι (familySheaf G I).obj star x.val := rfl

end CategoryTheory.Sheaf.RegularIndexedProduct
