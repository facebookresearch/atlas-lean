/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

/-!
# The scheme of `l`-th roots of unity represents `l`-th roots of unity

For a scheme `X` and `l ≥ 1`, the scheme `μ_{l,X} = X ×_ℤ Spec ℤ[t]/(tˡ - 1)` over `X`
(`rootsOfUnityScheme X l`) represents the functor on `X`-schemes sending `U` to the group of
`l`-th roots of unity in `Γ(U, ⊤)` (`rootsOfUnityFunctor X l`): an `X`-morphism `U → μ_{l,X}`
is the same as an `l`-th root of unity on `U`, namely the pullback of the coordinate `t`
(`representableBy`). Through Mathlib's `CommGrpObj.ofRepresentableBy`, `μ_{l,X}` is therefore a
commutative group object in `X`-schemes (`commGrpObj`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

/-- The root `t` of `tˡ - 1` in `ℤ[t]/(tˡ - 1)`. -/
abbrev rootT (l : ℕ) : rootsOfUnityAlgebra l := AdjoinRoot.root _

-- The root `t` of `tˡ - 1` satisfies `tˡ = 1`.
lemma rootT_pow (l : ℕ) : rootT l ^ l = 1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ l - Polynomial.C (1 : ℤ))
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_one] at h
  exact sub_eq_zero.1 h

-- An element of `rootsOfUnity l R`, as an element of `R`, has `l`-th power `1`.
lemma val_pow_eq_one {l : ℕ} {R : Type} [CommRing R] (ζ : rootsOfUnity l R) :
    ((ζ : Rˣ) : R) ^ l = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity l _).1 ζ.2, Units.val_one]

-- A morphism `U → Spec R` is `U → Spec Γ(U, ⊤) → Spec R`, for the ring map it induces.
lemma eq_toSpecΓ_comp {U : Scheme.{0}} {R : CommRingCat.{0}} (h : U ⟶ Spec R) :
    h = U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ h.appTop) := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

-- On global sections, `U → Spec Γ(U, ⊤) → Spec R` acts through the given ring map.
lemma toSpecΓ_comp_appTop {U : Scheme.{0}} {R : CommRingCat.{0}} (ψ : R ⟶ Γ(U, ⊤)) (x : R) :
    (U.toSpecΓ ≫ Spec.map ψ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x) = ψ.hom x := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    ← CommRingCat.comp_apply _ (Spec.map ψ).appTop, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_apply]

variable (X : Scheme.{0}) (l : ℕ)

/-- The functor on `X`-schemes sending `U` to the `l`-th roots of unity in `Γ(U, ⊤)`. -/
def rootsOfUnityFunctor : (Over X)ᵒᵖ ⥤ CommGrpCat.{0} where
  obj U := CommGrpCat.of (rootsOfUnity l Γ(U.unop.left, ⊤))
  map f := CommGrpCat.ofHom (restrictRootsOfUnity f.unop.left.appTop.hom l)
  map_id U := by
    ext ζ
    simp
  map_comp f g := by
    ext ζ
    simp only [restrictRootsOfUnity_coe_apply, CommGrpCat.hom_comp, CommGrpCat.hom_ofHom,
      MonoidHom.coe_comp, Function.comp_apply, unop_comp, Over.comp_left, Scheme.Hom.comp_appTop]
    exact CommRingCat.comp_apply _ _ _

/-- `rootsOfUnityScheme X l` (which is `μ_{l,X}` for `l ≥ 1`) as an `X`-scheme. -/
abbrev rootsOfUnityOver : Over X := Over.mk (rootsOfUnitySchemeHom X l)

/-- The projection `X ×_ℤ Spec ℤ[t]/(tˡ - 1) → Spec ℤ[t]/(tˡ - 1)`. -/
def rootsOfUnitySchemeSnd :
    rootsOfUnityScheme X l ⟶ Spec (CommRingCat.of (rootsOfUnityAlgebra l)) :=
  pullback.snd _ _

/-- The coordinate `t` on `X ×_ℤ Spec ℤ[t]/(tˡ - 1)`, the pullback of the root of `tˡ - 1`. -/
def coordinate : Γ(rootsOfUnityScheme X l, ⊤) :=
  (rootsOfUnitySchemeSnd X l).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (rootsOfUnityAlgebra l))).inv.hom (rootT l))

lemma coordinate_pow : coordinate X l ^ l = 1 := by
  rw [coordinate, ← map_pow, ← map_pow, rootT_pow]
  simp

variable {X l}

-- A morphism to `μ_{l,X}` is determined by its two projections.
lemma rootsOfUnityScheme_hom_ext {U : Scheme.{0}} {f g : U ⟶ rootsOfUnityScheme X l}
    (h₁ : f ≫ rootsOfUnitySchemeHom X l = g ≫ rootsOfUnitySchemeHom X l)
    (h₂ : f ≫ rootsOfUnitySchemeSnd X l = g ≫ rootsOfUnitySchemeSnd X l) : f = g :=
  pullback.hom_ext h₁ h₂

/-- The morphism to `X ×_ℤ Spec ℤ[t]/(tˡ - 1)` with given projections. -/
def rootsOfUnitySchemeLift {U : Scheme.{0}} (a : U ⟶ X)
    (b : U ⟶ Spec (CommRingCat.of (rootsOfUnityAlgebra l))) : U ⟶ rootsOfUnityScheme X l :=
  pullback.lift a b (specZIsTerminal.hom_ext _ _)

@[simp]
lemma rootsOfUnitySchemeLift_hom {U : Scheme.{0}} (a : U ⟶ X)
    (b : U ⟶ Spec (CommRingCat.of (rootsOfUnityAlgebra l))) :
    rootsOfUnitySchemeLift a b ≫ rootsOfUnitySchemeHom X l = a :=
  pullback.lift_fst _ _ _

@[simp]
lemma rootsOfUnitySchemeLift_snd {U : Scheme.{0}} (a : U ⟶ X)
    (b : U ⟶ Spec (CommRingCat.of (rootsOfUnityAlgebra l))) :
    rootsOfUnitySchemeLift a b ≫ rootsOfUnitySchemeSnd X l = b :=
  pullback.lift_snd _ _ _

-- The pullback of the coordinate along a morphism to `μ_{l,X}`.
lemma appTop_coordinate {U : Scheme.{0}} (f : U ⟶ rootsOfUnityScheme X l) :
    f.appTop.hom (coordinate X l) = (f ≫ rootsOfUnitySchemeSnd X l).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (rootsOfUnityAlgebra l))).inv.hom (rootT l)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coordinate]

/-- The ring map `ℤ[t]/(tˡ - 1) → R` sending `t` to an element `ζ` of `R` with `ζ ^ l = 1`, not
necessarily a unit (for `l = 0` every element qualifies). -/
def ringHomOfPowEq {R : Type} [CommRing R] (ζ : R) (hζ : ζ ^ l = 1) :
    rootsOfUnityAlgebra l →+* R :=
  AdjoinRoot.lift (Int.castRingHom R) ζ (by simp [hζ])

lemma ringHomOfPowEq_root {R : Type} [CommRing R] (ζ : R) (hζ : ζ ^ l = 1) :
    ringHomOfPowEq ζ hζ (rootT l) = ζ :=
  AdjoinRoot.lift_root _

/-- The `X`-morphism `U → X ×_ℤ Spec ℤ[t]/(tˡ - 1)` given by a section `ζ` of `U` with
`ζ ^ l = 1`, not necessarily a unit. -/
def homOfRootOfUnity (U : Over X) (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ l = 1) :
    U ⟶ rootsOfUnityOver X l :=
  Over.homMk (rootsOfUnitySchemeLift U.hom
    (U.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (ringHomOfPowEq ζ hζ))))
    (rootsOfUnitySchemeLift_hom _ _)

lemma homOfRootOfUnity_coordinate (U : Over X) (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ l = 1) :
    (homOfRootOfUnity U ζ hζ).left.appTop.hom (coordinate X l) = ζ := by
  rw [show (homOfRootOfUnity U ζ hζ).left = rootsOfUnitySchemeLift U.hom
    (U.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (ringHomOfPowEq ζ hζ))) from rfl,
    appTop_coordinate, rootsOfUnitySchemeLift_snd, toSpecΓ_comp_appTop, CommRingCat.hom_ofHom,
    ringHomOfPowEq_root]

-- An `X`-morphism to `μ_{l,X}` is determined by the pullback of the coordinate.
lemma hom_eq_homOfRootOfUnity {U : Over X} (φ : U ⟶ rootsOfUnityOver X l)
    (hφ : (φ.left.appTop.hom (coordinate X l)) ^ l = 1) :
    φ = homOfRootOfUnity U _ hφ := by
  ext1
  change φ.left = rootsOfUnitySchemeLift U.hom _
  apply rootsOfUnityScheme_hom_ext
  · rw [rootsOfUnitySchemeLift_hom]
    exact Over.w φ
  · rw [rootsOfUnitySchemeLift_snd, eq_toSpecΓ_comp (φ.left ≫ rootsOfUnitySchemeSnd X l)]
    congr 2
    ext1
    refine AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) ?_
    rw [CommRingCat.hom_ofHom, ringHomOfPowEq_root, appTop_coordinate, CommRingCat.comp_apply]

variable (X l) [NeZero l]

/-- For `l ≥ 1`, `X`-morphisms `U → μ_{l,X}` correspond to the units `ζ` of `Γ(U, ⊤)` with
`ζ ^ l = 1`, the `l`-th roots of unity on `U`. -/
def homEquivRootsOfUnity (U : Over X) :
    (U ⟶ rootsOfUnityOver X l) ≃ rootsOfUnity l Γ(U.left, ⊤) where
  toFun φ := rootsOfUnity.mkOfPowEq (φ.left.appTop.hom (coordinate X l))
    (by rw [← map_pow, coordinate_pow, map_one])
  invFun ζ := homOfRootOfUnity U _ (val_pow_eq_one ζ)
  left_inv φ := (hom_eq_homOfRootOfUnity φ _).symm
  right_inv ζ := by
    apply Subtype.ext
    apply Units.ext
    rw [rootsOfUnity.val_mkOfPowEq_coe, homOfRootOfUnity_coordinate]

lemma homEquivRootsOfUnity_apply_coe (U : Over X) (φ : U ⟶ rootsOfUnityOver X l) :
    ((homEquivRootsOfUnity X l U φ : Γ(U.left, ⊤)ˣ) : Γ(U.left, ⊤)) =
      φ.left.appTop.hom (coordinate X l) :=
  rootsOfUnity.val_mkOfPowEq_coe _ _

/-- The functor's value on `U`, as the group of `l`-th roots of unity in `Γ(U, ⊤)`. -/
def rootsOfUnityFunctorObjEquiv (U : Over X) :
    (rootsOfUnityFunctor X l ⋙ forget CommGrpCat).obj (op U) ≃ rootsOfUnity l Γ(U.left, ⊤) :=
  Equiv.refl _

/-- **The scheme of `l`-th roots of unity represents the `l`-th roots of unity.** For a scheme `X`
and `l ≥ 1`, the `X`-scheme `μ_{l,X} = X ×_ℤ Spec ℤ[t]/(tˡ - 1)` represents the functor sending an
`X`-scheme `U` to the group of `l`-th roots of unity in `Γ(U, ⊤)`: an `X`-morphism `U → μ_{l,X}`
corresponds to the `l`-th root of unity on `U` obtained by pulling back the coordinate `t`. -/
def representableBy :
    (rootsOfUnityFunctor X l ⋙ forget CommGrpCat).RepresentableBy (rootsOfUnityOver X l) where
  homEquiv {U} := (homEquivRootsOfUnity X l U).trans (rootsOfUnityFunctorObjEquiv X l U).symm
  homEquiv_comp {U U'} f g := by
    change homEquivRootsOfUnity X l U (f ≫ g) =
      restrictRootsOfUnity f.left.appTop.hom l (homEquivRootsOfUnity X l U' g)
    apply Subtype.ext
    apply Units.ext
    rw [restrictRootsOfUnity_coe_apply, homEquivRootsOfUnity_apply_coe,
      homEquivRootsOfUnity_apply_coe, Over.comp_left, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]

-- For `l ≥ 1`, `μ_{l,X}` is a commutative group object in `X`-schemes, its group law being that of
-- the `l`-th roots of unity through `representableBy`.
instance commGrpObj : CommGrpObj (rootsOfUnityOver X l) :=
  CommGrpObj.ofRepresentableBy _ (rootsOfUnityFunctor X l) (representableBy X l)

end MathlibExt.AlgebraicGeometry.RootsOfUnityScheme
