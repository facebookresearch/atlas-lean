/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.RelativeHom
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Framed extension maps over a changing base

A base-relative map has an actual algebra map over a specified base map
and a coefficient map into the native restriction of the target module.
Its framing square identifies the actual induced kernel map with this
coefficient map. No injectivity or surjectivity of either map is required.

Native scalar restriction supplies the linear and semilinear descriptions
of the kernel map. At the identity base, the native restriction identity
identifies these maps with the existing coefficient-relative maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k]

/-- An actual framed extension map over a base map and a restricted coefficient map. -/
structure BaseHom {S' S : CommAlgCat.{u} k}
    {M' : ModuleCat.{u} ↥S'} {M : ModuleCat.{u} ↥S}
    (f : S' ⟶ S) (α : M' ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    (e' : FramedSquareZeroExtension S' M') (e : FramedSquareZeroExtension S M) where
  /-- The actual algebra map between the extending algebras. -/
  hom : e'.E ⟶ e.E
  /-- The algebra map lies over the specified map of base algebras. -/
  comm : hom ≫ e.proj = e'.proj ≫ f
  /-- The actual kernel framing square commutes with the restricted coefficient map. -/
  frame : ∀ (x : ↥e'.ker) (hx : hom x.val ∈ e.ker),
    e.kerIso ⟨hom x.val, hx⟩ = α (e'.kerIso x)

namespace BaseHom

variable {S₀ S₁ S₂ : CommAlgCat.{u} k}
variable {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁}
variable {M₂ : ModuleCat.{u} ↥S₂}
variable {f : S₁ ⟶ S₀}
variable {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
variable {e₁ : FramedSquareZeroExtension S₁ M₁} {e₀ : FramedSquareZeroExtension S₀ M₀}

/-- The native restriction identity gives the coefficient map for the relative identity. -/
def idCoefficient (M : ModuleCat.{u} ↥S₀) :
    M ⟶ (ModuleCat.restrictScalars
      (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom).obj M :=
  (ModuleCat.restrictScalarsId'App
    (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom rfl M).inv

@[simp]
theorem idCoefficient_apply (M : ModuleCat.{u} ↥S₀) (x : M) :
    idCoefficient M x = x := rfl

/-- The native linear-to-restriction correspondence gives the same semilinear coefficient map. -/
def coefficientSemilinear (f : S₁ ⟶ S₀)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) :
    M₁.carrier →ₛₗ[f.hom.toRingHom] M₀.carrier :=
  (ModuleCat.semilinearMapAddEquiv f.hom.toRingHom M₁ M₀).symm α

@[simp]
theorem coefficientSemilinear_apply (f : S₁ ⟶ S₀)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) (x : M₁) :
    coefficientSemilinear f α x = α x := rfl

/-- Compose coefficient maps through the native direct-to-iterated restriction comparison. -/
def compCoefficient (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    (β : M₂ ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj M₁)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) :
    M₂ ⟶ (ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M₀ :=
  β ≫ (ModuleCat.restrictScalars g.hom.toRingHom).map α ≫
    (ModuleCat.restrictScalarsComp'App g.hom.toRingHom f.hom.toRingHom
      (g ≫ f).hom.toRingHom rfl M₀).inv

@[simp]
theorem compCoefficient_apply (g : S₂ ⟶ S₁) (f : S₁ ⟶ S₀)
    (β : M₂ ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj M₁)
    (α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀) (x : M₂) :
    compCoefficient g f β α x = α (β x) := rfl

/-- Maps over fixed base and coefficient maps are determined by their algebra maps. -/
@[ext]
theorem ext {r t : BaseHom f α e₁ e₀} (h : r.hom = t.hom) : r = t := by
  cases r
  cases t
  cases h
  rfl

/-- The projected value of the actual algebra map is the specified base image. -/
theorem map_proj (r : BaseHom f α e₁ e₀) (x : ↥e₁.E) :
    e₀.proj.hom (r.hom x) = f.hom (e₁.proj.hom x) := by
  simpa using congrArg (fun h : e₁.E ⟶ S₀ => h.hom x) r.comm

/-- The actual algebra map sends the source kernel into the target kernel. -/
theorem ker_mem (r : BaseHom f α e₁ e₀) (x : ↥e₁.E) (hx : x ∈ e₁.ker) :
    r.hom x ∈ e₀.ker := by
  rw [e₀.ker_eq, RingHom.mem_ker]
  change e₀.proj.hom (r.hom x) = 0
  rw [r.map_proj]
  have hx0 : e₁.proj.hom x = 0 := RingHom.mem_ker.mp (e₁.ker_eq ▸ hx)
  rw [hx0, map_zero]

/-- The native relative identity has its actual identity algebra map. -/
def id (e : FramedSquareZeroExtension S₀ M₀) :
    BaseHom (𝟙 S₀) (idCoefficient M₀) e e where
  hom := 𝟙 e.E
  comm := by rw [Category.id_comp, Category.comp_id]
  frame x hx := by
    change e.kerIso ⟨x.val, hx⟩ = e.kerIso x
    exact congrArg e.kerIso (Subtype.ext rfl)

@[simp]
theorem id_hom (e : FramedSquareZeroExtension S₀ M₀) :
    (BaseHom.id e).hom = 𝟙 e.E := rfl

/-- The actual kernel with its stored canonical base action, as a native module object. -/
abbrev kernelObject {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e : FramedSquareZeroExtension S M) : ModuleCat.{u} ↥S :=
  letI := e.kerMod
  ModuleCat.of ↥S ↥e.ker

/-- The actual kernel map is semilinear over the specified map of base rings. -/
def kernelSemilinear (r : BaseHom f α e₁ e₀) :
    letI := e₁.kerMod
    letI := e₀.kerMod
    ↥e₁.ker →ₛₗ[f.hom.toRingHom] ↥e₀.ker := by
  letI := e₁.kerMod
  letI := e₀.kerMod
  exact
    { toFun := fun x => ⟨r.hom x.val, r.ker_mem x.val x.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact r.hom.hom.map_add x.val y.val
      map_smul' := by
        intro s x
        apply e₀.kerIso.injective
        change e₀.kerIso ⟨r.hom ((s • x : ↥e₁.ker) : ↥e₁.E), _⟩ =
          e₀.kerIso (f.hom.toRingHom s • (⟨r.hom x.val, _⟩ : ↥e₀.ker))
        have hα := (coefficientSemilinear f α).map_smulₛₗ s (e₁.kerIso x)
        simpa only [r.frame, LinearEquiv.map_smul, coefficientSemilinear_apply] using hα }

/-- Native scalar restriction presents the same kernel function as a base-linear module morphism. -/
def kernelHom (r : BaseHom f α e₁ e₀) :
    kernelObject e₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj (kernelObject e₀) :=
  (ModuleCat.semilinearMapAddEquiv f.hom.toRingHom (kernelObject e₁)
    (kernelObject e₀)) r.kernelSemilinear

/-- The underlying linear map retains the native restricted target module dictionary. -/
def kernelMap (r : BaseHom f α e₁ e₀) :
    letI := e₁.kerMod
    ↥e₁.ker →ₗ[↥S₁]
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj (kernelObject e₀)).carrier :=
  r.kernelHom.hom

@[simp]
theorem kernelMap_val (r : BaseHom f α e₁ e₀) (x : ↥e₁.ker) :
    @Subtype.val ↥e₀.E (fun z => z ∈ e₀.ker) (r.kernelMap x) = r.hom x.val := rfl

/-- The actual kernel map realizes the coefficient framing square. -/
@[simp]
theorem kernelMap_frame (r : BaseHom f α e₁ e₀) (x : ↥e₁.ker) :
    e₀.kerIso (show ↥e₀.ker from r.kernelMap x) =
      (show M₀.carrier from α (e₁.kerIso x)) := by
  change e₀.kerIso ⟨r.hom x.val, r.ker_mem x.val x.property⟩ =
    (show M₀.carrier from α (e₁.kerIso x))
  exact r.frame x (r.ker_mem x.val x.property)

/-- The actual algebra map sends framed kernel coordinates through the restricted coefficient map. -/
theorem map_kerIso_symm (r : BaseHom f α e₁ e₀) (m : M₁) :
    r.hom (e₁.kerIso.symm m).val =
      (e₀.kerIso.symm (show M₀.carrier from α m)).val := by
  let y : ↥e₀.ker :=
    ⟨r.hom (e₁.kerIso.symm m).val,
      r.ker_mem (e₁.kerIso.symm m).val (e₁.kerIso.symm m).property⟩
  have hy : e₀.kerIso y = (show M₀.carrier from α m) := by
    calc
      e₀.kerIso y =
          (show M₀.carrier from α (e₁.kerIso (e₁.kerIso.symm m))) :=
        r.frame (e₁.kerIso.symm m)
          (r.ker_mem (e₁.kerIso.symm m).val (e₁.kerIso.symm m).property)
      _ = (show M₀.carrier from α m) :=
        @congrArg M₁.carrier M₀.carrier
          (fun z : M₁.carrier => (show M₀.carrier from α z))
          (e₁.kerIso (e₁.kerIso.symm m)) m (e₁.kerIso.apply_symm_apply m)
  have h : y = e₀.kerIso.symm (show M₀.carrier from α m) :=
    e₀.kerIso.injective
      (hy.trans (e₀.kerIso.apply_symm_apply (show M₀.carrier from α m)).symm)
  exact congrArg (fun z : ↥e₀.ker => z.val) h

section IdentityBase

variable {A B : ModuleCat.{u} ↥S₀}
variable {a : FramedSquareZeroExtension S₀ A} {b : FramedSquareZeroExtension S₀ B}

/-- The native restriction identity turns an identity-base coefficient map into a linear map. -/
def relativeCoefficient
    (α : A ⟶ (ModuleCat.restrictScalars
      (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom).obj B) :
    A.carrier →ₗ[↥S₀] B.carrier :=
  (α ≫ (ModuleCat.restrictScalarsId'App
    (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom rfl B).hom).hom

@[simp]
theorem relativeCoefficient_apply
    (α : A ⟶ (ModuleCat.restrictScalars
      (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom).obj B) (x : A) :
    relativeCoefficient α x = (show B.carrier from α x) := rfl

/-- Identity-base maps recover the existing coefficient-relative map type. -/
def toRelativeHom
    {α : A ⟶ (ModuleCat.restrictScalars
      (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom).obj B}
    (r : BaseHom (𝟙 S₀) α a b) : RelativeHom (relativeCoefficient α) a b where
  hom := r.hom
  comm := by simpa only [Category.comp_id] using r.comm
  frame x hx := by
    change b.kerIso ⟨r.hom x.val, hx⟩ = (show B.carrier from α (a.kerIso x))
    exact r.frame x hx

/-- The native inverse restriction identity supplies the coefficient map of an existing relative map. -/
def ofRelativeHomCoefficient (φ : A.carrier →ₗ[↥S₀] B.carrier) :
    A ⟶ (ModuleCat.restrictScalars
      (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom).obj B :=
  ModuleCat.ofHom (X := A) (Y := B) φ ≫ idCoefficient B

/-- Every existing coefficient-relative map is an actual identity-base map. -/
def ofRelativeHom {φ : A.carrier →ₗ[↥S₀] B.carrier} (r : RelativeHom φ a b) :
    BaseHom (𝟙 S₀) (ofRelativeHomCoefficient φ) a b where
  hom := r.hom
  comm := by simpa only [Category.comp_id] using r.comm
  frame x hx := by
    change b.kerIso ⟨r.hom x.val, hx⟩ = φ (a.kerIso x)
    exact r.frame x hx

/-- At a fixed identity-base coefficient map, the bridge is an actual equivalence. -/
def equivRelativeHom
    (α : A ⟶ (ModuleCat.restrictScalars
      (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom).obj B)
    (a : FramedSquareZeroExtension S₀ A) (b : FramedSquareZeroExtension S₀ B) :
    BaseHom (𝟙 S₀) α a b ≃ RelativeHom (relativeCoefficient α) a b where
  toFun := toRelativeHom
  invFun r :=
    { hom := r.hom
      comm := by simpa only [Category.comp_id] using r.comm
      frame x hx := by
        change b.kerIso ⟨r.hom x.val, hx⟩ = relativeCoefficient α (a.kerIso x)
        exact r.frame x hx }
  left_inv r := by cases r; rfl
  right_inv r := by cases r; rfl

@[simp]
theorem toRelativeHom_hom
    {α : A ⟶ (ModuleCat.restrictScalars
      (𝟙 S₀ : CommAlgCat.Hom S₀ S₀).hom.toRingHom).obj B}
    (r : BaseHom (𝟙 S₀) α a b) : (BaseHom.toRelativeHom r).hom = r.hom := rfl

@[simp]
theorem ofRelativeHom_hom {φ : A.carrier →ₗ[↥S₀] B.carrier}
    (r : RelativeHom φ a b) : (BaseHom.ofRelativeHom r).hom = r.hom := rfl

end IdentityBase

end BaseHom
end CommAlgCat.FramedSquareZeroExtension
