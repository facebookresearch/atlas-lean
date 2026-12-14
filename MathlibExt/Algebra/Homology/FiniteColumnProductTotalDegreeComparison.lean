/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.FiniteSupportProducts
public import MathlibExt.Algebra.Homology.ResolutionProductTailNaturality

/-!
# Chosen diagonal products under finite-column target postcomposition

Finite resolution-column support earns the native total after target
postcomposition. Finite-limit preservation compares the original chosen
product objects in every degree, retaining all integer diagonal projections
and their naturality under bicomplex maps. These degreewise maps provide the
product comparison needed for a separate cochain compatibility proof.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Limits.FiniteSupportProducts

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  (H : D ⥤ E) [H.Additive]

local notation "KH" => H.op.mapBicomplexInt K

/-- Finite column support earns the native total of the postcomposed bicomplex. -/
theorem hasTotal_map_of_finiteColumns
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
    (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r)) :
    KH.HasTotal (.down ℤ) := by
  classical
  intro n
  let I := {p : ℤ × ℤ // p.1 + p.2 = n}
  change HasCoproduct (fun p : I => (KH.X p.val.1).X p.val.2)
  let X : I → E := fun p => Opposite.unop ((KH.X p.val.1).X p.val.2)
  let e : ℕ ↪ I :=
    ⟨fun r => ⟨(n - (r : ℤ), (r : ℤ)), by omega⟩,
      by intro a c h; have he := congrArg (fun p : I => p.val.2) h; omega⟩
  let s := (Finset.range b.toNat).map e
  have hzero : ∀ p, p ∉ s → IsZero (X p) := by
    intro p hp
    have hn : ¬ (0 ≤ p.val.2 ∧ p.val.2 < b) := by
      intro hr
      apply hp
      apply Finset.mem_map.mpr
      have hc : (p.val.2.toNat : ℤ) = p.val.2 := Int.toNat_of_nonneg hr.1
      have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
      refine ⟨p.val.2.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · have h := p.property; dsimp [e]; omega
      · exact hc
    by_cases hr : p.val.2 < 0
    · exact (H.op.map_isZero (hz p.val.1 p.val.2 hr)).unop
    · exact (H.op.map_isZero (hupper p.val.1 p.val.2 (by omega))).unop
  letI : HasProduct X := hasProduct_of_finiteSupport X s hzero
  refine HasColimit.mk ⟨Cofan.mk (Opposite.op (∏ᶜ X)) (fun p => (Pi.π X p).op), ?_⟩
  refine Cofan.IsColimit.mk _ (fun c => (Pi.lift (fun p => (c.inj p).unop)).op) ?_ ?_
  · intro c p
    change (Pi.π X p).op ≫ (Pi.lift (fun i => (c.inj i).unop)).op = c.inj p
    simpa only [← op_comp, Pi.lift_π, Quiver.Hom.op_unop]
  · intro c f hf
    apply Quiver.Hom.unop_inj
    apply Pi.hom_ext
    intro p
    have h : (Pi.π X p).op ≫ f = c.inj p := hf p
    simpa only [unop_comp, Quiver.Hom.unop_op, Pi.lift_π] using
      congrArg Quiver.Hom.unop h

variable [K.HasTotal (.down ℤ)] [PreservesFiniteLimits H]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local instance : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

/-- The mapped original positive diagonal fan is limiting by finite support. -/
def mappedPositiveTotalFanIsLimit (n : ℤ) :
    IsLimit (Fan.mk (H.obj (K.oppositeTotalComplex.X n))
      (fun p : ℕ => H.map (K.oppositeTotalProjection (n - (p : ℤ)) (p : ℤ) n (by omega)))) := by
  apply mappedFanIsLimit
    (fun p : ℕ => Opposite.unop ((K.X (n - (p : ℤ))).X (p : ℤ)))
      (Finset.range b.toNat) H _ _ (K.oppositeTotalPositiveFanIsLimit hz n)
  intro p hp
  have hp' : ¬ p < b.toNat := by simpa only [Finset.mem_range] using hp
  have hn : b.toNat ≤ p := Nat.le_of_not_gt hp'
  have hb : b ≤ (p : ℤ) := by
    by_cases h : 0 ≤ b
    · have hc : (b.toNat : ℤ) = b := Int.toNat_of_nonneg h; omega
    · omega
  exact (hupper (n - (p : ℤ)) (p : ℤ) hb).unop

/-- Target postcomposition compares the actual chosen product objects in every degree. -/
def finiteColumnTotalDegreeIso (n : ℤ) :
    H.obj (K.oppositeTotalComplex.X n) ≅ KH.oppositeTotalComplex.X n :=
  IsLimit.conePointUniqueUpToIso (mappedPositiveTotalFanIsLimit K H hz b hupper n)
    (KH.oppositeTotalPositiveFanIsLimit (fun q r hr => H.op.map_isZero (hz q r hr)) n)

/-- The comparison retains every positive diagonal projection. -/
@[reassoc]
theorem finiteColumnTotalDegreeIso_positive_projection (n : ℤ) (p : ℕ) :
    (finiteColumnTotalDegreeIso K H hz b hupper n).hom ≫
      KH.oppositeTotalProjection (n - (p : ℤ)) (p : ℤ) n (by omega) =
        H.map (K.oppositeTotalProjection (n - (p : ℤ)) (p : ℤ) n (by omega)) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk p)

/-- The same characteristic holds on all original integer diagonal coordinates. -/
@[reassoc]
theorem finiteColumnTotalDegreeIso_projection (q r n : ℤ) (h : q + r = n) :
    (finiteColumnTotalDegreeIso K H hz b hupper n).hom ≫
      KH.oppositeTotalProjection q r n h = H.map (K.oppositeTotalProjection q r n h) := by
  by_cases hr : 0 ≤ r
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, (p : ℤ) = r := ⟨r.toNat, Int.toNat_of_nonneg hr⟩
    have hq : q = n - (p : ℤ) := by omega
    subst q
    exact finiteColumnTotalDegreeIso_positive_projection K H hz b hupper n p
  · exact ((H.op.map_isZero (hz q r (by omega))).unop).eq_of_tgt _ _

section Naturality

variable (L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [L.HasTotal (.down ℤ)]
  (hzL : ∀ q r : ℤ, r < 0 → IsZero ((L.X q).X r))
  (bL : ℤ) (hupperL : ∀ q r : ℤ, bL ≤ r → IsZero ((L.X q).X r))

local instance : (H.op.mapBicomplexInt L).HasTotal (.down ℤ) :=
  hasTotal_map_of_finiteColumns L H hzL bL hupperL

/-- Bicomplex morphisms preserve the degree comparisons and original total projections. -/
@[reassoc]
theorem finiteColumnTotalDegreeIso_naturality (w : K ⟶ L) (n : ℤ) :
    H.map ((oppositeTotalMap w).f n) ≫
        (finiteColumnTotalDegreeIso K H hz b hupper n).hom =
      (finiteColumnTotalDegreeIso L H hzL bL hupperL n).hom ≫
        (oppositeTotalMap (H.op.mapBicomplexIntFunctor.map w)).f n := by
  apply (KH.oppositeTotalPositiveFanIsLimit
    (fun q r hr => H.op.map_isZero (hz q r hr)) n).hom_ext
  rintro ⟨p⟩
  change (H.map ((oppositeTotalMap w).f n) ≫
      (finiteColumnTotalDegreeIso K H hz b hupper n).hom) ≫
        KH.oppositeTotalProjection (n - (p : ℤ)) (p : ℤ) n (by omega) = _
  simp only [Category.assoc]
  rw [finiteColumnTotalDegreeIso_projection, ← Functor.map_comp,
    oppositeTotalMap_projection, oppositeTotalMap_projection]
  change H.map (_ ≫ ((w.f (n - (p : ℤ))).f (p : ℤ)).unop) =
    (finiteColumnTotalDegreeIso L H hzL bL hupperL n).hom ≫
      (_ ≫ H.map ((w.f (n - (p : ℤ))).f (p : ℤ)).unop)
  simp only [Functor.map_comp, ← Category.assoc, finiteColumnTotalDegreeIso_projection]

end Naturality

end HomologicalComplex₂
