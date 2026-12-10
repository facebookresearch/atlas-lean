/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackUniversal
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Reframing

/-!
# Naturality and composition of base pullback

An algebra map of framed extensions induces the compatible-pair map
$(a, s') \mapsto (h(a), s')$ on their base pullbacks. Its coefficient map is the
native restriction of the original coefficient map.

Pullback by the identity recovers the original extension after the identity
restriction isomorphism changes its framing. Successive pullbacks along
$S'' \to S' \to S$ flatten to pullback along the composite. The coefficient
comparison goes from restriction by the composite to successive restriction;
the direct pullback is reframed by this actual linear equivalence.

All comparison maps are compatible-pair lifts. Their inverses and naturality
follow from the two pullback coordinates, for arbitrary base maps and modules.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' S'' : CommAlgCat.{u} k}
variable {M N P : ModuleCat.{u} ↥S}

/-- Restriction along the identity algebra map identifies the coefficient module with M. -/
def basePullbackIdentityCoefficient (M : ModuleCat.{u} ↥S) :
    (ModuleCat.restrictScalars (𝟙 S : S ⟶ S).hom.toRingHom).obj M ≅ M :=
  ModuleCat.restrictScalarsId'App (𝟙 S : S ⟶ S).hom.toRingHom (by ext a; rfl) M

/-- The native coefficient comparison goes from composite to successive restriction. -/
def basePullbackCompositionCoefficient (M : ModuleCat.{u} ↥S)
    (f : S' ⟶ S) (g : S'' ⟶ S') :
    (ModuleCat.restrictScalars (g ≫ f).hom.toRingHom).obj M ≅
      (ModuleCat.restrictScalars g.hom.toRingHom).obj
        ((ModuleCat.restrictScalars f.hom.toRingHom).obj M) :=
  ModuleCat.restrictScalarsComp'App g.hom.toRingHom f.hom.toRingHom
    (g ≫ f).hom.toRingHom (by ext a; rfl) M

/-- The original-coordinate map of a pullback followed by a relative extension map. -/
def basePullbackMapBase (f : S' ⟶ S) {φ : M.carrier →ₗ[↥S] N.carrier}
    {e₁ : FramedSquareZeroExtension S M} {e₂ : FramedSquareZeroExtension S N}
    (r : RelativeHom φ e₁ e₂) :
    BaseHom f ((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)) (e₁.basePullback f) e₂ where
  hom := e₁.basePullbackFst f ≫ r.hom
  comm := by
    change @Eq (e₁.basePullbackRing f ⟶ S)
      ((e₁.basePullbackFst f ≫ r.hom) ≫ e₂.proj) (e₁.basePullbackProj f ≫ f)
    rw [Category.assoc, r.comm, e₁.basePullback_comm f]
  frame x hx := by
    change e₂.kerIso ⟨r.hom x.val.val.1, hx⟩ =
      φ (e₁.kerIso (e₁.basePullbackKernelFst f x))
    exact r.frame (e₁.basePullbackKernelFst f x) hx

/-- Pullback restricts the coefficient map of an actual relative extension map. -/
def basePullbackMapRelative (f : S' ⟶ S) {φ : M.carrier →ₗ[↥S] N.carrier}
    {e₁ : FramedSquareZeroExtension S M} {e₂ : FramedSquareZeroExtension S N}
    (r : RelativeHom φ e₁ e₂) :
    RelativeHom ((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom
      (e₁.basePullback f) (e₂.basePullback f) :=
  basePullbackFactorRelative e₂ f _ (basePullbackMapBase f r)

/-- Pullback of a relative map applies its algebra map to the original coordinate. -/
@[simp]
theorem basePullbackMapRelative_val (f : S' ⟶ S)
    {φ : M.carrier →ₗ[↥S] N.carrier}
    {e₁ : FramedSquareZeroExtension S M} {e₂ : FramedSquareZeroExtension S N}
    (r : RelativeHom φ e₁ e₂) (x : ↥(e₁.basePullback f).E) :
    ((basePullbackMapRelative f r).hom x).val = (r.hom x.val.1, x.val.2) := rfl

/-- Pullback of a framing-preserving map retains the restricted framing. -/
def basePullbackMap (f : S' ⟶ S) {e₁ e₂ : FramedSquareZeroExtension S M}
    (h : Hom e₁ e₂) : Hom (e₁.basePullback f) (e₂.basePullback f) :=
  (basePullbackMapRelative f (RelativeHom.ofHom h)).toHom

/-- The pullback map keeps the new base coordinate unchanged. -/
@[simp]
theorem basePullbackMap_val (f : S' ⟶ S) {e₁ e₂ : FramedSquareZeroExtension S M}
    (h : Hom e₁ e₂) (x : ↥(e₁.basePullback f).E) :
    ((basePullbackMap f h).hom x).val = (h.hom x.val.1, x.val.2) := rfl

/-- The original-coordinate square of a pullback map commutes. -/
@[reassoc]
theorem basePullbackMap_fst (f : S' ⟶ S) {e₁ e₂ : FramedSquareZeroExtension S M}
    (h : Hom e₁ e₂) :
    (basePullbackMap f h).hom ≫ e₂.basePullbackFst f =
      e₁.basePullbackFst f ≫ h.hom :=
  basePullbackFactorRelative_fst e₂ f _
    (basePullbackMapBase f (RelativeHom.ofHom h))

/-- Pullback retains the identity relative extension map. -/
@[simp]
theorem basePullbackMapRelative_id (f : S' ⟶ S) (e : FramedSquareZeroExtension S M) :
    basePullbackMapRelative f (RelativeHom.id e) = RelativeHom.id (e.basePullback f) := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply e.basePullback_ext f <;> rfl

/-- Relative pullback maps compose with the native restricted coefficient maps. -/
theorem basePullbackMapRelative_comp (f : S' ⟶ S)
    {φ : M.carrier →ₗ[↥S] N.carrier} {ψ : N.carrier →ₗ[↥S] P.carrier}
    {e₁ : FramedSquareZeroExtension S M} {e₂ : FramedSquareZeroExtension S N}
    {e₃ : FramedSquareZeroExtension S P}
    (r : RelativeHom φ e₁ e₂) (s : RelativeHom ψ e₂ e₃) :
    basePullbackMapRelative f (r.comp s) =
      (basePullbackMapRelative f r).comp (basePullbackMapRelative f s) := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply e₃.basePullback_ext f <;> rfl

/-- Pullback retains the identity framed extension map. -/
@[simp]
theorem basePullbackMap_id (f : S' ⟶ S) (e : FramedSquareZeroExtension S M) :
    basePullbackMap f (Hom.id e) = Hom.id (e.basePullback f) := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply e.basePullback_ext f <;> rfl

/-- Pullback of framed extension maps respects composition. -/
theorem basePullbackMap_comp (f : S' ⟶ S) {e₁ e₂ e₃ : FramedSquareZeroExtension S M}
    (h : Hom e₁ e₂) (i : Hom e₂ e₃) :
    basePullbackMap f (h.comp i) = (basePullbackMap f h).comp (basePullbackMap f i) := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply e₃.basePullback_ext f <;> rfl

/-- Base pullback is a functor to extensions with restricted coefficients. -/
def basePullbackFunctor (f : S' ⟶ S) :
    FramedSquareZeroExtension S M ⥤
      FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M) where
  obj e := e.basePullback f
  map h := basePullbackMap f h
  map_id e := basePullbackMap_id f e
  map_comp h i := basePullbackMap_comp f h i

/-- Base pullback preserves equivalence of framed square-zero extensions. -/
theorem Equiv.basePullback (f : S' ⟶ S) {e₁ e₂ : FramedSquareZeroExtension S M}
    (h : e₁.Equiv e₂) : (e₁.basePullback f).Equiv (e₂.basePullback f) := by
  obtain ⟨a, ha, hframe⟩ := h
  exact (basePullbackMap f (Hom.ofIso a ha hframe)).equiv

/-- The identity-pullback comparison reads the original algebra coordinate. -/
def basePullbackIdentityHom (e : FramedSquareZeroExtension S M) :
    Hom (e.basePullback (𝟙 S))
      (e.reframe (basePullbackIdentityCoefficient M).symm.toLinearEquiv) where
  hom := e.basePullbackFst (𝟙 S)
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact x.property
  frame x hx := by
    change e.kerIso ⟨x.val.val.1, hx⟩ =
      e.kerIso (e.basePullbackKernelFst (𝟙 S) x)
    exact congrArg e.kerIso (Subtype.ext rfl)

/-- The reverse identity comparison takes $a$ to the compatible pair $(a,\operatorname{proj}(a))$. -/
def basePullbackIdentityInv (e : FramedSquareZeroExtension S M) :
    Hom (e.reframe (basePullbackIdentityCoefficient M).symm.toLinearEquiv)
      (e.basePullback (𝟙 S)) where
  hom := e.basePullbackLift (𝟙 S) (𝟙 e.E) e.proj
    (by
      change @Eq (e.E ⟶ S) ((𝟙 e.E) ≫ e.proj) (e.proj ≫ (𝟙 S))
      rw [Category.id_comp, Category.comp_id])
  comm := e.basePullbackLift_proj (𝟙 S) _ _ _
  frame x hx := by
    change e.kerIso ⟨x.val, _⟩ = e.kerIso x
    exact congrArg e.kerIso (Subtype.ext rfl)

/-- Identity pullback recovers the original extension with explicitly transported framing. -/
def basePullbackIdentityIso (e : FramedSquareZeroExtension S M) :
    e.basePullback (𝟙 S) ≅
      e.reframe (basePullbackIdentityCoefficient M).symm.toLinearEquiv where
  hom := basePullbackIdentityHom e
  inv := basePullbackIdentityInv e
  hom_inv_id := by
    apply Hom.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    apply e.basePullback_ext (𝟙 S)
    · rfl
    · exact x.property
  inv_hom_id := by
    apply Hom.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl

/-- The inverse identity comparison is the actual compatible-pair lift. -/
@[simp]
theorem basePullbackIdentityInv_val (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    ((basePullbackIdentityInv e).hom x).val = (x, e.proj.hom x) := rfl

/-- The identity comparison commutes with every framing-preserving extension map. -/
@[reassoc]
theorem basePullbackIdentity_naturality {e₁ e₂ : FramedSquareZeroExtension S M}
    (h : Hom e₁ e₂) :
    (basePullbackMap (𝟙 S) h).hom ≫ (basePullbackIdentityHom e₂).hom =
      (basePullbackIdentityHom e₁).hom ≫ h.hom :=
  basePullbackMap_fst (𝟙 S) h

/-- Flattening the original and new-base coordinates gives the composite pullback map. -/
def basePullbackCompositionHom (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (g : S'' ⟶ S') :
    Hom ((e.basePullback f).basePullback g)
      ((e.basePullback (g ≫ f)).reframe
        (basePullbackCompositionCoefficient M f g).toLinearEquiv) where
  hom := e.basePullbackLift (g ≫ f)
    ((e.basePullback f).basePullbackFst g ≫ e.basePullbackFst f)
    ((e.basePullback f).basePullbackProj g) (by
      let innerFst : (e.basePullback f).basePullbackRing g ⟶ e.basePullbackRing f :=
        (e.basePullback f).basePullbackFst g
      let outerProj : (e.basePullback f).basePullbackRing g ⟶ S'' :=
        (e.basePullback f).basePullbackProj g
      have hinner : innerFst ≫ e.basePullbackProj f = outerProj ≫ g :=
        (e.basePullback f).basePullback_comm g
      change @Eq ((e.basePullback f).basePullbackRing g ⟶ S)
        ((innerFst ≫ e.basePullbackFst f) ≫ e.proj) (outerProj ≫ (g ≫ f))
      rw [Category.assoc, e.basePullback_comm f, ← Category.assoc,
        hinner, Category.assoc])
  comm := e.basePullbackLift_proj (g ≫ f) _ _ _
  frame x hx := by
    change e.kerIso ⟨x.val.val.1.val.1, _⟩ = e.kerIso ⟨x.val.val.1.val.1, _⟩
    exact congrArg e.kerIso (Subtype.ext rfl)

/-- The intermediate compatible pair reconstructs the missing $S'$ coordinate as $g(t)$. -/
def basePullbackCompositionInner (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (g : S'' ⟶ S') :
    (e.basePullback (g ≫ f)).E ⟶ (e.basePullback f).E :=
  e.basePullbackLift f (e.basePullbackFst (g ≫ f))
    (e.basePullbackProj (g ≫ f) ≫ g) (by
      change @Eq (e.basePullbackRing (g ≫ f) ⟶ S)
        (e.basePullbackFst (g ≫ f) ≫ e.proj) ((e.basePullbackProj (g ≫ f) ≫ g) ≫ f)
      rw [Category.assoc]
      exact e.basePullback_comm (g ≫ f))

/-- The reverse composition comparison lifts $(a,t)$ to $((a,g(t)),t)$. -/
def basePullbackCompositionInv (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (g : S'' ⟶ S') :
    Hom ((e.basePullback (g ≫ f)).reframe
      (basePullbackCompositionCoefficient M f g).toLinearEquiv)
      ((e.basePullback f).basePullback g) where
  hom := (e.basePullback f).basePullbackLift g
    (basePullbackCompositionInner e f g) (e.basePullbackProj (g ≫ f))
    (e.basePullbackLift_proj f _ _ _)
  comm := (e.basePullback f).basePullbackLift_proj g _ _ _
  frame x hx := by
    change e.kerIso ⟨x.val.val.1, _⟩ = e.kerIso ⟨x.val.val.1, _⟩
    exact congrArg e.kerIso (Subtype.ext rfl)

/-- Successive base pullbacks are isomorphic after the native coefficient composition bridge. -/
def basePullbackCompositionIso (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (g : S'' ⟶ S') :
    (e.basePullback f).basePullback g ≅
      (e.basePullback (g ≫ f)).reframe
        (basePullbackCompositionCoefficient M f g).toLinearEquiv where
  hom := basePullbackCompositionHom e f g
  inv := basePullbackCompositionInv e f g
  hom_inv_id := by
    apply Hom.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    apply (e.basePullback f).basePullback_ext g
    · apply e.basePullback_ext f
      · rfl
      · exact x.property.symm
    · rfl
  inv_hom_id := by
    apply Hom.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    apply e.basePullback_ext (g ≫ f) <;> rfl

/-- The composition comparison flattens the actual two-stage compatible pair. -/
@[simp]
theorem basePullbackCompositionHom_val (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (g : S'' ⟶ S')
    (x : ↥((e.basePullback f).basePullback g).E) :
    ((basePullbackCompositionHom e f g).hom x).val = (x.val.1.val.1, x.val.2) := rfl

/-- The inverse composition comparison inserts the image of the final base coordinate. -/
@[simp]
theorem basePullbackCompositionInv_val (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (g : S'' ⟶ S') (x : ↥(e.basePullback (g ≫ f)).E) :
    ((basePullbackCompositionInv e f g).hom x).val.1.val = (x.val.1, g.hom x.val.2) := rfl

/-- The composition comparison commutes with pullback of an extension map at both stages. -/
@[reassoc]
theorem basePullbackComposition_naturality (f : S' ⟶ S) (g : S'' ⟶ S')
    {e₁ e₂ : FramedSquareZeroExtension S M} (h : Hom e₁ e₂) :
    (basePullbackMap g (basePullbackMap f h)).hom ≫
      (basePullbackCompositionHom e₂ f g).hom =
        (basePullbackCompositionHom e₁ f g).hom ≫ (basePullbackMap (g ≫ f) h).hom := by
  apply e₂.basePullbackHom_ext (g ≫ f)
  · apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  · apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl

end CommAlgCat.FramedSquareZeroExtension
