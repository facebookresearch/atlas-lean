/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstantGroupSchemeAction
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite étale group schemes over separably closed fields are constant

* `AlgebraicGeometry.Scheme.isMonHom_hom_of_iso`: over a connected base `S`, let `F` be a group
  object over `S` and `e : F ≅ ∐_P S` an isomorphism of `S`-schemes with a constant scheme. Then `e`
  is a homomorphism onto the constant group scheme on `P`, for the group law on `P` transported
  from the group of points of `F` (`AlgebraicGeometry.Scheme.groupOfIso`,
  `AlgebraicGeometry.Scheme.pointsEquivOfIso`);
* `AlgebraicGeometry.Scheme.bijective_toUnit_comp`: the points of such an `F` do not change under
  base change to a connected `S`-scheme;
* `AlgebraicGeometry.Scheme.finiteEtaleIsoConstant`: a finite étale scheme `F` over a separably
  closed field `k` is the constant scheme on the primes of its ring of functions, through Mathlib's
  `Algebra.FormallyEtale.equivPiOfIsSepClosed` (its ring of functions is `k^{F(k)}`);
* `AlgebraicGeometry.Scheme.isMonHom_finiteEtaleIsoConstant`: so a finite étale group scheme over
  a separably closed field is the constant group scheme on its group of `k`-points.

With `bijective_toUnit_comp` for `T = Spec k̄`, the map `F(k) → F(k̄)` is a bijection.
-/

@[expose] public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

universe u

namespace AlgebraicGeometry.Scheme

section Transport

variable {S : Scheme.{u}} [ConnectedSpace S] {P : Type u} {F : Over S} (e : F ≅ constant S P)

instance : ConnectedSpace (𝟙_ (Over S)).left := ‹ConnectedSpace S›

/-- Over a connected base, the points of an `S`-scheme isomorphic to the constant scheme on `P`
are the elements of `P`. -/
noncomputable def pointsEquivOfIso : P ≃ (𝟙_ (Over S) ⟶ F) :=
  (constantHomEquivOfConnected (G := P) (𝟙_ (Over S))).symm.trans e.homToEquiv.symm

lemma pointsEquivOfIso_comp_hom (p : P) : pointsEquivOfIso e p ≫ e.hom = constantPoint S P p := by
  apply (constantHomEquiv S P _).injective
  ext x
  simp [pointsEquivOfIso, constantHomEquivOfConnected, constantPoint, Iso.homToEquiv]

/-- The group structure on `P` transported from the group of points of `F`. -/
noncomputable abbrev groupOfIso [GrpObj F] : Group P := (pointsEquivOfIso e).group

lemma comp_hom_eq_toUnit_comp {T : Over S} (f : T ⟶ F) (V : T.left.Opens) (p : P)
    (hV : ∀ x ∈ V, constantHomEquiv S P T (f ≫ e.hom) x = p) :
    (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T) ≫ f =
      toUnit _ ≫ pointsEquivOfIso e p := by
  rw [← cancel_mono e.hom]
  apply (constantHomEquiv S P _).injective
  ext v
  rw [Category.assoc, Category.assoc, pointsEquivOfIso_comp_hom, constantHomEquiv_comp_apply,
    constantHomEquiv_toUnit_comp_constantPoint]
  exact hV _ v.2

omit [ConnectedSpace S] in
lemma eq_toUnit_comp_constantPoint {T : Over S} [ConnectedSpace T.left]
    (c : T ⟶ constant S P) :
    c = toUnit T ≫ constantPoint S P (constantHomEquivOfConnected T c) := by
  apply (constantHomEquiv S P T).injective
  ext x
  rw [constantHomEquiv_toUnit_comp_constantPoint]
  exact (constantHomEquiv S P T c).isLocallyConstant.apply_eq_of_preconnectedSpace _ _

include e in
/-- Over a connected base, the points of an `S`-scheme isomorphic to a constant scheme do not
change under base change to a connected `S`-scheme `T`. -/
theorem bijective_toUnit_comp (T : Over S) [ConnectedSpace T.left] :
    Function.Bijective fun f : 𝟙_ (Over S) ⟶ F ↦ toUnit T ≫ f := by
  constructor
  · intro f f' h
    obtain ⟨q, rfl⟩ := (pointsEquivOfIso e).surjective f
    obtain ⟨q', rfl⟩ := (pointsEquivOfIso e).surjective f'
    congr 1
    have h' : toUnit T ≫ constantPoint S P q = toUnit T ≫ constantPoint S P q' := by
      rw [← pointsEquivOfIso_comp_hom, ← pointsEquivOfIso_comp_hom, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ e.hom) h
    obtain ⟨t⟩ : Nonempty T.left := inferInstance
    have := congrArg (fun c ↦ constantHomEquiv S P T c t) h'
    simp only [constantHomEquiv_toUnit_comp_constantPoint] at this
    exact this
  · intro h
    refine ⟨pointsEquivOfIso e (constantHomEquivOfConnected T (h ≫ e.hom)), ?_⟩
    rw [← cancel_mono e.hom]
    simp only [Category.assoc, pointsEquivOfIso_comp_hom]
    exact (eq_toUnit_comp_constantPoint _).symm

variable [GrpObj F]

/-- Under an isomorphism `e : F ≅ ∐_P S` with a group object `F`, over a connected base, products
of points of `F` go to products of locally constant functions for the transported group law. -/
lemma constantHomEquiv_mul_comp_hom {T : Over S} (f g : T ⟶ F) :
    letI := groupOfIso e
    constantHomEquiv S P T ((f * g) ≫ e.hom) =
      constantHomEquiv S P T (f ≫ e.hom) * constantHomEquiv S P T (g ≫ e.hom) := by
  let _ := groupOfIso e
  ext x
  set φ := constantHomEquiv S P T (f ≫ e.hom)
  set ψ := constantHomEquiv S P T (g ≫ e.hom)
  let V : T.left.Opens := locallyConstantFiber φ (φ x) ⊓ locallyConstantFiber ψ (ψ x)
  have hx : x ∈ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]; exact ⟨rfl, rfl⟩
  obtain ⟨v, hv⟩ := hx
  let ιV : Over.mk (V.ι ≫ T.hom) ⟶ T := Over.homMk V.ι
  have hf := comp_hom_eq_toUnit_comp e f V (φ x) fun y hy ↦ hy.1
  have hg := comp_hom_eq_toUnit_comp e g V (ψ x) fun y hy ↦ hy.2
  have hfg : ιV ≫ (f * g) ≫ e.hom = toUnit _ ≫ constantPoint S P (φ x * ψ x) := by
    rw [← Category.assoc, MonObj.comp_mul, hf, hg, ← MonObj.comp_mul, Category.assoc]
    congr 1
    rw [← pointsEquivOfIso_comp_hom e]
    congr 1
    exact ((pointsEquivOfIso e).apply_symm_apply _).symm
  rw [LocallyConstant.coe_mul, Pi.mul_apply, ← hv, show V.ι v = ιV.left v from rfl,
    ← constantHomEquiv_comp_apply, hfg, constantHomEquiv_toUnit_comp_constantPoint]
  change _ = φ (V.ι v) * ψ (V.ι v)
  rw [hv]

/-- **A group object isomorphic to a constant scheme is a constant group scheme.** Over a connected
base `S`, if a group object `F` over `S` is isomorphic, as an `S`-scheme, to the constant scheme
`∐_P S`, then the isomorphism is a homomorphism of group objects onto the constant group scheme on
`P` with the group law transported from the points of `F`. -/
theorem isMonHom_hom_of_iso :
    letI := groupOfIso e
    IsMonHom e.hom := by
  let _ := groupOfIso e
  constructor
  · apply (constantHomEquiv S P _).injective
    have h1 : (MonObj.one : 𝟙_ (Over S) ⟶ F) = pointsEquivOfIso e 1 := by
      rw [show (pointsEquivOfIso e) 1 = 1 from (pointsEquivOfIso e).apply_symm_apply 1,
        Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [h1, pointsEquivOfIso_comp_hom, MonObj.ofRepresentableBy_one]
    ext x
    change constantHomEquiv S P _ (constantPoint S P 1) x =
      constantHomEquiv S P _ ((constantHomEquiv S P _).symm 1) x
    rw [constantPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · apply (constantHomEquiv S P _).injective
    have hμ : (MonObj.mul : F ⊗ F ⟶ F) = fst F F * snd F F := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have hμ' : (e.hom ⊗ₘ e.hom) ≫ MonObj.mul = (fst F F ≫ e.hom) * (snd F F ≫ e.hom) := by
      have : (e.hom ⊗ₘ e.hom) = lift (fst F F ≫ e.hom) (snd F F ≫ e.hom) := by
        ext1 <;> simp
      rw [Hom.mul_def, this]
    rw [hμ, hμ', constantHomEquiv_mul_comp_hom, constantHomEquiv_mul]

end Transport

section SepClosed

variable {k : Type u} [Field k] (F : Over (Spec (.of k)))

/-- The `k`-algebra structure on the global sections of a scheme over `Spec k`. -/
noncomputable abbrev sectionsAlgebra : Algebra k Γ(F.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ F.hom.appTop).hom.toAlgebra

variable [IsFinite F.hom] [Etale F.hom]

instance : IsAffine F.left := isAffine_of_isAffineHom F.hom

lemma etale_sectionsAlgebra :
    letI := sectionsAlgebra F
    Algebra.Etale k Γ(F.left, ⊤) := by
  have h : F.hom.appTop.hom.Etale := HasRingHomProperty.iff_of_isAffine.mp ‹Etale F.hom›
  have h' : ((Scheme.ΓSpecIso (.of k)).inv ≫ F.hom.appTop).hom.Etale :=
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)) h
  exact h'

omit [Etale F.hom] in
lemma finite_sectionsAlgebra :
    letI := sectionsAlgebra F
    Module.Finite k Γ(F.left, ⊤) := by
  have h : F.hom.appTop.hom.Finite := Scheme.Hom.finite_appTop F.hom
  have h' : ((Scheme.ΓSpecIso (.of k)).inv ≫ F.hom.appTop).hom.Finite :=
    RingHom.Finite.comp h (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  exact h'

variable [IsSepClosed k]

/-- The `k`-points of a finite étale `k`-scheme `F`, over a separably closed field: the primes of
its ring of functions. -/
abbrev finiteEtalePoints : Type u := PrimeSpectrum Γ(F.left, ⊤)

instance : Finite (finiteEtalePoints F) := by
  let _ := sectionsAlgebra F
  have := finite_sectionsAlgebra F
  have := IsArtinianRing.of_finite k Γ(F.left, ⊤)
  infer_instance

/-- The ring of functions of a finite étale scheme over a separably closed field `k` is
`k^{F(k)}`. -/
noncomputable def sectionsEquivPi :
    letI := sectionsAlgebra F
    Γ(F.left, ⊤) ≃ₐ[k] (finiteEtalePoints F → k) :=
  letI := sectionsAlgebra F
  have := etale_sectionsAlgebra F
  Algebra.FormallyEtale.equivPiOfIsSepClosed k Γ(F.left, ⊤)

/-- `sectionsEquivPi` as a ring isomorphism. -/
noncomputable def sectionsRingEquiv : Γ(F.left, ⊤) ≃+* (finiteEtalePoints F → k) :=
  letI := sectionsAlgebra F
  (sectionsEquivPi F).toRingEquiv

lemma sectionsRingEquiv_symm_comp_algebraMap :
    (sectionsRingEquiv F).symm.toRingHom.comp (algebraMap k (finiteEtalePoints F → k)) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ F.hom.appTop).hom := by
  let _ := sectionsAlgebra F
  ext c
  exact (sectionsEquivPi F).symm.commutes c

/-- **A finite étale scheme over a separably closed field is constant.** -/
noncomputable def finiteEtaleIsoConstant :
    F ≅ constant (Spec (.of k)) (finiteEtalePoints F) :=
  Over.isoMk (F.left.isoSpec ≪≫
      Scheme.Spec.mapIso (sectionsRingEquiv F).symm.toCommRingCatIso.op ≪≫
      (constantIsoSpec k (finiteEtalePoints F)).symm) (by
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [constant_hom_eq, Iso.inv_hom_id_assoc]
    have h : CommRingCat.ofHom (algebraMap k (finiteEtalePoints F → k)) ≫
        (sectionsRingEquiv F).symm.toCommRingCatIso.hom =
          (Scheme.ΓSpecIso (.of k)).inv ≫ F.hom.appTop := by
      ext1
      exact sectionsRingEquiv_symm_comp_algebraMap F
    change F.left.isoSpec.hom ≫ Spec.map (sectionsRingEquiv F).symm.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (finiteEtalePoints F → k))) = F.hom
    rw [← Spec.map_comp, h, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
      Category.assoc, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id])

/-- **Finite étale group schemes over separably closed fields are constant.** For a finite étale
group scheme `F` over a separably closed field `k`, the isomorphism `finiteEtaleIsoConstant F` of
`F` with the constant scheme on its set of points is a homomorphism of group objects onto the
constant group scheme, for the group law of the `k`-points of `F` (`pointsEquivOfIso`). -/
theorem isMonHom_finiteEtaleIsoConstant [GrpObj F] :
    letI := groupOfIso (finiteEtaleIsoConstant F)
    IsMonHom (finiteEtaleIsoConstant F).hom :=
  isMonHom_hom_of_iso _

end SepClosed

end AlgebraicGeometry.Scheme
