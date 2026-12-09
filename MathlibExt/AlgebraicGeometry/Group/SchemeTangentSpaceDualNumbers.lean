/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpace
public import MathlibExt.RingTheory.LocalRing.CotangentSpaceDualNumber
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.DualNumber

/-!
# The tangent space of a scheme as dual-number points

For a scheme `X` over a field `k` and a `k`-point `p` of `X`, the tangent space of `X` at `p` is the
set of morphisms `Spec k[ε] → X` over `k` restricting to `p` on `Spec k`: a tangent vector `v`
gives `Spec k[ε] → Spec 𝒪_{X,x} → X` for the `k`-algebra map `𝒪_{X,x} → k[ε]` with
`ε`-coefficient `v([m])` at `m ∈ 𝔪_x`.

## Main results

* `AlgebraicGeometry.Scheme.tangentSpaceEquivDualNumberPoints`, with the formula
  `AlgebraicGeometry.Scheme.tangentSpaceEquivDualNumberPoints_apply_coe`.

Reference: the Stacks project, version of 14 July 2026 (commit `4ac4815`), Tags 0B2C and 0B2D,
at a `k`-rational point.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Limits IsLocalRing TrivSqZeroExt

namespace AlgebraicGeometry

universe u

attribute [local instance] Scheme.stalkAlgebra

variable {k : Type u} [Field k]

namespace SchemeTangentSpaceDualNumbers

-- The structure map `Spec k[ε] → Spec k`.
private abbrev structMap : Spec (.of (DualNumber k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))

-- A ring map from a local `k`-algebra with residue field `k` to `k` that is `k`-linear and kills
-- the maximal ideal is the residue map.
private lemma eq_lift {R : Type*} [CommRing R] [IsLocalRing R] [Algebra k R]
    (hres : Function.Surjective (algebraMap k (ResidueField R))) (ψ : R →+* k)
    (hψ : ∀ c, ψ (algebraMap k R c) = c) (hm : ∀ m ∈ maximalIdeal R, ψ m = 0) (r : R) :
    ψ r = CotangentSpaceKaehler.lift hres r := by
  have h := hm _ (CotangentSpaceKaehler.sub_lift_mem hres r)
  rwa [map_sub, hψ, sub_eq_zero] at h

-- The stalk map of a `k`-point at the closed point of `Spec k` is `k`-linear.
private lemma stalkClosedPointTo_algebraMap {X : Over (Spec (.of k))}
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) (c : k) :
    (Scheme.stalkClosedPointTo p.left).hom
      (algebraMap k (X.left.presheaf.stalk (Scheme.pointOfSection p)) c) = c := by
  have hw : p.left ≫ X.hom = 𝟙 _ := by simp
  have hcat : (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop ≫
      X.left.presheaf.germ ⊤ (p.left (closedPoint k)) (TopologicalSpace.Opens.mem_top _) ≫
        Scheme.stalkClosedPointTo p.left = 𝟙 _ := by
    erw [Scheme.germ_stalkClosedPointTo p.left ⊤ (TopologicalSpace.Opens.mem_top _)]
    rw [← Category.assoc X.hom.appTop]
    change _ ≫ (X.hom.appTop ≫ p.left.appTop) ≫ _ = _
    rw [← Scheme.Hom.comp_appTop, hw, Scheme.Hom.id_appTop]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, eqToHom_op,
      eqToHom_map]
    erw [Category.id_comp, eqToHom_refl, Category.id_comp, Iso.inv_hom_id]
  exact congrArg (fun F => F.hom c) hcat

variable {X : Over (Spec (.of k))} (p : 𝟙_ (Over (Spec (.of k))) ⟶ X)

-- The morphism `Spec k[ε] → X` of a `k`-algebra map `𝒪_{X,x} → k[ε]`.
private def toPoint (φ : X.left.presheaf.stalk (Scheme.pointOfSection p) →ₐ[k] DualNumber k) :
    Spec (.of (DualNumber k)) ⟶ X.left :=
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.left.fromSpecStalk (Scheme.pointOfSection p)

private lemma toPoint_comp_hom
    (φ : X.left.presheaf.stalk (Scheme.pointOfSection p) →ₐ[k] DualNumber k) :
    toPoint p φ ≫ X.hom = structMap := by
  have hcat : (Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (X.hom (Scheme.pointOfSection p))
        (TopologicalSpace.Opens.mem_top _) ≫
        X.hom.stalkMap (Scheme.pointOfSection p) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop ≫
        X.left.presheaf.germ ⊤ (Scheme.pointOfSection p) (TopologicalSpace.Opens.mem_top _) := by
    rw [Scheme.Hom.germ_stalkMap]
    rfl
  rw [toPoint, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  have hc : (((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (X.hom (Scheme.pointOfSection p))
        (TopologicalSpace.Opens.mem_top _)) ≫ X.hom.stalkMap (Scheme.pointOfSection p)).hom c =
      algebraMap k (X.left.presheaf.stalk (Scheme.pointOfSection p)) c := by
    rw [Category.assoc, hcat]
    rfl
  exact (congrArg φ hc).trans (φ.commutes c)

-- At the `k`-point `p`, the stalk map of `p` is the residue map `c`.
private lemma stalkClosedPointTo_eq_lift (r : X.left.presheaf.stalk (Scheme.pointOfSection p)) :
    (Scheme.stalkClosedPointTo p.left).hom r = CotangentSpaceKaehler.lift
      (Scheme.surjective_algebraMap_residueField_pointOfSection p) r := by
  refine eq_lift _ (Scheme.stalkClosedPointTo p.left).hom (stalkClosedPointTo_algebraMap p)
    (fun m hm => ?_) r
  by_contra h
  exact (mem_maximalIdeal _).1 hm
    ((Scheme.isLocalHom_stalkClosedPointTo p.left).map_nonunit _ (isUnit_iff_ne_zero.2 h))

private lemma specFst_comp_toPoint
    (φ : X.left.presheaf.stalk (Scheme.pointOfSection p) →ₐ[k] DualNumber k) :
    Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) ≫ toPoint p φ = p.left := by
  conv_rhs => rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk p.left]
  rw [toPoint, ← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  change (φ r).fst = _
  rw [CotangentSpaceDualNumber.fst_eq_lift
    (Scheme.surjective_algebraMap_residueField_pointOfSection p) φ]
  exact (stalkClosedPointTo_eq_lift p r).symm

private instance : IsLocalHom (CommRingCat.Hom.hom (CommRingCat.ofHom (fstHom k k k).toRingHom)) :=
  ⟨fun _ ha => isUnit_iff_isUnit_fst.2 ha⟩

private lemma point_eq (q : Spec (.of (DualNumber k)) ⟶ X.left)
    (hb : Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) ≫ q = p.left) :
    Scheme.pointOfSection p = q (closedPoint (CommRingCat.of (DualNumber k))) := by
  have h1 : Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) (closedPoint (CommRingCat.of k)) =
      closedPoint (CommRingCat.of (DualNumber k)) := Spec_closedPoint
  have h2 := congrArg (fun f : Spec (.of k) ⟶ X.left => f (closedPoint (CommRingCat.of k))) hb
  exact h2.symm.trans ((Scheme.Hom.comp_apply _ _ _).trans (congrArg q h1))

-- The `k`-algebra map `𝒪_{X,x} → k[ε]` of a morphism `Spec k[ε] → X` over `k` restricting to `p`.
private def ofPointHom (q : Spec (.of (DualNumber k)) ⟶ X.left)
    (hb : Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) ≫ q = p.left) :
    X.left.presheaf.stalk (Scheme.pointOfSection p) ⟶ .of (DualNumber k) :=
  (X.left.presheaf.stalkCongr (Inseparable.of_eq (point_eq p q hb))).hom ≫
    Scheme.stalkClosedPointTo q

private lemma ofPointHom_algebraMap (q : Spec (.of (DualNumber k)) ⟶ X.left)
    (ha : q ≫ X.hom = structMap)
    (hb : Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) ≫ q = p.left) (c : k) :
    (ofPointHom p q hb).hom (algebraMap k _ c) = algebraMap k (DualNumber k) c := by
  have hcat : (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop ≫
      X.left.presheaf.germ ⊤ (Scheme.pointOfSection p) (TopologicalSpace.Opens.mem_top _) ≫
        ofPointHom p q hb = CommRingCat.ofHom (algebraMap k (DualNumber k)) := by
    rw [ofPointHom, TopCat.Presheaf.stalkCongr_hom]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc,
      Scheme.germ_stalkClosedPointTo q ⊤ (TopologicalSpace.Opens.mem_top _)]
    rw [← Category.assoc X.hom.appTop]
    change _ ≫ (X.hom.appTop ≫ q.appTop) ≫ _ = _
    rw [← Scheme.Hom.comp_appTop, ha]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, eqToHom_op,
      eqToHom_map]
    erw [eqToHom_refl, Category.id_comp]
    rw [Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact congrArg (fun F => F.hom c) hcat

-- The `k`-algebra map of a morphism `Spec k[ε] → X` over `k` restricting to `p`.
private def ofPoint (q : Spec (.of (DualNumber k)) ⟶ X.left) (ha : q ≫ X.hom = structMap)
    (hb : Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) ≫ q = p.left) :
    X.left.presheaf.stalk (Scheme.pointOfSection p) →ₐ[k] DualNumber k :=
  { (ofPointHom p q hb).hom with commutes' := ofPointHom_algebraMap p q ha hb }

private lemma isLocalHom_ofHom
    (φ : X.left.presheaf.stalk (Scheme.pointOfSection p) →ₐ[k] DualNumber k) :
    IsLocalHom (CommRingCat.ofHom φ.toRingHom).hom :=
  ⟨fun r hr => by
    by_contra hnu
    exact isUnit_iff_ne_zero.1 (isUnit_iff_isUnit_fst.1 hr)
      (CotangentSpaceDualNumber.fst_eq_zero_of_mem φ ((mem_maximalIdeal _).2 hnu))⟩

private lemma toPoint_ofPoint (q : Spec (.of (DualNumber k)) ⟶ X.left) (ha : q ≫ X.hom = structMap)
    (hb : Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) ≫ q = p.left) :
    toPoint p (ofPoint p q ha hb) = q := by
  have hφ : CommRingCat.ofHom (ofPoint p q ha hb).toRingHom = ofPointHom p q hb :=
    CommRingCat.ofHom_hom _
  rw [toPoint, hφ, ofPointHom, Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom]
  exact (congrArg (fun g => Spec.map (Scheme.stalkClosedPointTo q) ≫ g)
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk _)).trans
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk q)

-- `k`-algebra maps `𝒪_{X,x} → k[ε]` are the morphisms `Spec k[ε] → X` over `k` restricting to
-- `p`.
private def pointsEquiv :
    (X.left.presheaf.stalk (Scheme.pointOfSection p) →ₐ[k] DualNumber k) ≃
      {q : Spec (.of (DualNumber k)) ⟶ X.left //
        q ≫ X.hom = structMap ∧ Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) ≫ q = p.left}
    where
  toFun φ := ⟨toPoint p φ, toPoint_comp_hom p φ, specFst_comp_toPoint p φ⟩
  invFun q := ofPoint p q.1 q.2.1 q.2.2
  left_inv φ := by
    refine AlgHom.ext fun r => ?_
    have hloc := isLocalHom_ofHom p φ
    let xf : (x : X.left) × {f : X.left.presheaf.stalk x ⟶ .of (DualNumber k) //
        IsLocalHom f.hom} := ⟨Scheme.pointOfSection p, ⟨CommRingCat.ofHom φ.toRingHom, hloc⟩⟩
    have hs : (SpecToEquivOfLocalRing X.left (.of (DualNumber k))).symm xf = toPoint p φ :=
      SpecToEquivOfLocalRing_symm_apply _ _ xf
    have he : SpecToEquivOfLocalRing X.left (.of (DualNumber k)) (toPoint p φ) = xf := by
      rw [← hs, Equiv.apply_symm_apply]
    obtain ⟨_, h2⟩ := SpecToEquivOfLocalRing_eq_iff.1 he
    rw [SpecToEquivOfLocalRing_apply_snd_coe] at h2
    change ((X.left.presheaf.stalkCongr _).hom ≫ Scheme.stalkClosedPointTo (toPoint p φ)).hom r =
      φ r
    rw [h2]
    erw [← Category.assoc, TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkCongr_hom,
      TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp]
    rfl
  right_inv q := Subtype.ext (toPoint_ofPoint p q.1 q.2.1 q.2.2)

end SchemeTangentSpaceDualNumbers

open SchemeTangentSpaceDualNumbers in
/-- The tangent space of a scheme `X` over a field `k` at a `k`-rational point `p` is in bijection
with the set of morphisms `Spec k[ε] → X` over `k`, where `k[ε]` is the ring of dual numbers
(`ε² = 0`), that restrict to `p` on `Spec k`. -/
def Scheme.tangentSpaceEquivDualNumberPoints {X : Over (Spec (.of k))}
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Scheme.tangentSpace X p ≃
      {q : Spec (.of (DualNumber k)) ⟶ X.left //
        q ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ∧
          Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom) ≫ q = p.left} :=
  (IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber
    (Scheme.surjective_algebraMap_residueField_pointOfSection p)).trans (pointsEquiv p)

/-- For a scheme `X` over a field `k` with a `k`-rational point `p` with underlying point `x`, the
morphism `Spec k[ε] → X` of a tangent vector `v` at `p` is `Spec k[ε] → Spec 𝒪_{X,x} → X`, the
spectrum of the `k`-algebra map `φ_v : 𝒪_{X,x} → k[ε]` of `v` followed by the canonical morphism;
`φ_v` has constant term `c(r)` at `r ∈ 𝒪_{X,x}`, the scalar in `k` with the same residue as `r`,
and `ε`-coefficient `v([m])` at `m ∈ 𝔪_x`
(`IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber_apply_fst` and `_apply_snd`). -/
@[simp]
theorem Scheme.tangentSpaceEquivDualNumberPoints_apply_coe {X : Over (Spec (.of k))}
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) (v : Scheme.tangentSpace X p) :
    (Scheme.tangentSpaceEquivDualNumberPoints p v).1 =
      Spec.map (CommRingCat.ofHom (IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber
        (Scheme.surjective_algebraMap_residueField_pointOfSection p) v).toRingHom) ≫
        X.left.fromSpecStalk (Scheme.pointOfSection p) := by
  rfl

end AlgebraicGeometry
