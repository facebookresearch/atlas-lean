/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaseHom

/-!
# Composition of maps between framed extensions over different bases

The native scalar-restriction comparison composes the coefficient maps
while the actual algebra maps compose over the same composite base map.
Kernel maps, identity laws and associativity retain these actual maps.
The construction uses no invertibility or exactness hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.BaseHom

variable {k : Type v} [CommRing k]
variable {S₀ S₁ S₂ S₃ : CommAlgCat.{u} k}
variable {M₀ : ModuleCat.{u} ↥S₀} {M₁ : ModuleCat.{u} ↥S₁}
variable {M₂ : ModuleCat.{u} ↥S₂} {M₃ : ModuleCat.{u} ↥S₃}
variable {f : S₁ ⟶ S₀} {g : S₂ ⟶ S₁} {h : S₃ ⟶ S₂}
variable {α : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₀}
variable {β : M₂ ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj M₁}
variable {γ : M₃ ⟶ (ModuleCat.restrictScalars h.hom.toRingHom).obj M₂}
variable {e₀ : FramedSquareZeroExtension S₀ M₀} {e₁ : FramedSquareZeroExtension S₁ M₁}
variable {e₂ : FramedSquareZeroExtension S₂ M₂} {e₃ : FramedSquareZeroExtension S₃ M₃}

/-- Compose actual extension maps over the same composite base and coefficient maps. -/
def comp (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    BaseHom (g ≫ f) (compCoefficient g f β α) e₂ e₀ where
  hom := q.hom ≫ r.hom
  comm := by
    rw [Category.assoc, r.comm, ← Category.assoc, q.comm, Category.assoc]
  frame x hx := by
    have hy := q.ker_mem x.val x.property
    change e₀.kerIso ⟨r.hom (q.hom x.val), hx⟩ =
      compCoefficient g f β α (e₂.kerIso x)
    rw [compCoefficient_apply]
    exact (r.frame ⟨q.hom x.val, hy⟩ hx).trans (congrArg α (q.frame x hy))

@[simp]
theorem comp_hom (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    (q.comp r).hom = q.hom ≫ r.hom := rfl

/-- The native restriction identity is a left coefficient identity. -/
@[simp]
theorem id_compCoefficient : compCoefficient (𝟙 S₁) f (idCoefficient M₁) α = α := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The native restriction identity is a right coefficient identity. -/
@[simp]
theorem compCoefficient_id : compCoefficient f (𝟙 S₀) α (idCoefficient M₀) = α := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The native coefficient-restriction comparisons compose associatively. -/
theorem compCoefficient_assoc :
    compCoefficient (h ≫ g) f (compCoefficient h g γ β) α =
      compCoefficient h (g ≫ f) γ (compCoefficient g f β α) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The relative identity on the source is a left identity. -/
@[simp]
theorem id_comp (r : BaseHom f α e₁ e₀) : (id e₁).comp r = r := by
  apply BaseHom.ext
  exact Category.id_comp r.hom

/-- The relative identity on the target is a right identity. -/
@[simp]
theorem comp_id (r : BaseHom f α e₁ e₀) : r.comp (id e₀) = r := by
  apply BaseHom.ext
  exact Category.comp_id r.hom

/-- Actual base-relative extension composition is associative. -/
theorem comp_assoc (t : BaseHom h γ e₃ e₂) (q : BaseHom g β e₂ e₁)
    (r : BaseHom f α e₁ e₀) : (t.comp q).comp r = t.comp (q.comp r) := by
  apply BaseHom.ext
  exact Category.assoc t.hom q.hom r.hom

/-- The actual semilinear kernel maps compose over the composite base-ring map. -/
theorem kernelSemilinear_comp (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    letI := e₂.kerMod
    letI := e₁.kerMod
    letI := e₀.kerMod
    (q.comp r).kernelSemilinear = r.kernelSemilinear.comp q.kernelSemilinear := by
  letI := e₂.kerMod
  letI := e₁.kerMod
  letI := e₀.kerMod
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The actual linear kernel morphisms compose through the same native restriction comparison. -/
theorem kernelHom_comp (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀) :
    (q.comp r).kernelHom = compCoefficient g f q.kernelHom r.kernelHom := by
  letI : Module ↥S₂ (kernelObject e₂).carrier := e₂.kerMod
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The actual kernel map of the identity uses the native inverse restriction identity. -/
@[simp]
theorem kernelHom_id (e : FramedSquareZeroExtension S₀ M₀) :
    (id e).kernelHom = (ModuleCat.restrictScalarsId ↥S₀).inv.app (kernelObject e) := by
  letI : Module ↥S₀ (kernelObject e).carrier := e.kerMod
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The literal kernel values compose without a change of their algebra carriers. -/
@[simp]
theorem kernelMap_comp_val (q : BaseHom g β e₂ e₁) (r : BaseHom f α e₁ e₀)
    (x : ↥e₂.ker) :
    @Subtype.val ↥e₀.E (fun z => z ∈ e₀.ker) ((q.comp r).kernelMap x) =
      @Subtype.val ↥e₀.E (fun z => z ∈ e₀.ker)
        (r.kernelMap (show ↥e₁.ker from q.kernelMap x)) := rfl

end CommAlgCat.FramedSquareZeroExtension.BaseHom
