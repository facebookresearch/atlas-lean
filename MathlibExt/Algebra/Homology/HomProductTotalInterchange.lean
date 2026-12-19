/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomProductTotalCochains
public import MathlibExt.Algebra.Homology.HomComplex.Map
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Natural Hom/product-total interchange as a complex isomorphism

The target is the actual native opposite total of the row-Hom bicomplex.
Both coordinate fans are constructed and shown to be limits. The resulting
complex maps use the signed cochain equivalence and its exact differential law.
No acyclicity, K-injectivity or convergence assumption is used.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.HomComplex
universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)] (L : CochainComplex C ℤ)

/-- The actual row morphism at arbitrary resolution indices, without its total sign. -/
def physicalRowArrow (r s : ℤ) : physicalRow K s ⟶ physicalRow K r :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map
    (Quiver.Hom.op (K.flip.d r s))

@[simp]
lemma physicalRowArrow_f (r s q : ℤ) :
    (physicalRowArrow K r s).f q = ((K.X q).d r s).unop := rfl

lemma physicalRowArrow_zero (r s : ℤ) (h : ¬ (ComplexShape.down ℤ).Rel r s) :
    physicalRowArrow K r s = 0 := by
  ext q
  rw [physicalRowArrow_f, (K.X q).shape r s h]
  rfl

lemma physicalRowArrow_comp (r s t : ℤ) :
    physicalRowArrow K s t ≫ physicalRowArrow K r s = 0 := by
  ext q
  change ((K.X q).d s t).unop ≫ ((K.X q).d r s).unop = 0
  rw [← unop_comp, (K.X q).d_comp_d, unop_zero]

private lemma homMap_id_zero (M N : CochainComplex C ℤ) :
    CochainComplex.HomComplex.map (𝟙 L) (0 : M ⟶ N) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change mapLinear (𝟙 L) (0 : M ⟶ N) n z = 0
  apply Cochain.ext
  intro i q hiq
  simp only [mapLinear_v, HomologicalComplex.zero_f, comp_zero, Cochain.zero_v]

/-- Native row-Hom bicomplex in the opposite category: beta is first, r is second. -/
def rowHomDual : HomologicalComplex₂ AddCommGrpCat.{v}ᵒᵖ
    (ComplexShape.down ℤ) (ComplexShape.down ℤ) where
  X β :=
    { X := fun r => op ((CochainComplex.HomComplex L (physicalRow K r)).X β)
      d := fun r s => ((CochainComplex.HomComplex.map (𝟙 L)
        (physicalRowArrow K r s)).f β).op
      shape := by
        intro r s h
        rw [physicalRowArrow_zero K r s h, homMap_id_zero L]
        rfl
      d_comp_d' := by
        intro r s t _ _
        apply Quiver.Hom.unop_inj
        change (CochainComplex.HomComplex.map (𝟙 L) (physicalRowArrow K s t)).f β ≫
          (CochainComplex.HomComplex.map (𝟙 L) (physicalRowArrow K r s)).f β = 0
        rw [← HomologicalComplex.comp_f,
          CochainComplex.HomComplex.map_comp, Category.id_comp,
          physicalRowArrow_comp K, homMap_id_zero L]
        rfl }
  d β β' :=
    { f := fun r => ((CochainComplex.HomComplex L (physicalRow K r)).d β' β).op
      comm' := by
        intro r s _
        apply Quiver.Hom.unop_inj
        exact (CochainComplex.HomComplex.map (𝟙 L) (physicalRowArrow K r s)).comm β' β }
  shape := by
    intro β β' h
    apply HomologicalComplex.Hom.ext
    funext r
    apply Quiver.Hom.unop_inj
    exact (CochainComplex.HomComplex L (physicalRow K r)).shape β' β h
  d_comp_d' := by
    intro β β' β'' _ _
    apply HomologicalComplex.Hom.ext
    funext r
    apply Quiver.Hom.unop_inj
    exact (CochainComplex.HomComplex L (physicalRow K r)).d_comp_d β'' β' β

instance rowHomDual_hasTotal : (rowHomDual K L).HasTotal (ComplexShape.down ℤ) := by
  unfold HasTotal
  infer_instance

/-- The target product total uses the native total in AddCommGrpCat.op. -/
abbrev rowHomProductTotal : CochainComplex AddCommGrpCat.{v} ℤ :=
  physicalProductTotal (rowHomDual K L)

@[simp]
lemma rowHomDual_physicalRow (r : ℤ) :
    physicalRow (rowHomDual K L) r = CochainComplex.HomComplex L (physicalRow K r) := rfl

@[simp]
lemma rowHomDual_step_f (r β : ℤ) :
    (physicalRowStep (rowHomDual K L) r).f β =
      (CochainComplex.HomComplex.map (𝟙 L) (physicalRowStep K r)).f β := rfl

/-- The actual product-total projection onto a row-Hom cochain group. -/
def rowHomTotalπ (n r : ℤ) :
    (rowHomProductTotal K L).X n ⟶ AddCommGrpCat.of (Cochain L (physicalRow K r) (n - r)) :=
  physicalProductTotalπ (rowHomDual K L) (n - r) r n (by omega)

def rowHomTotalFan (n : ℤ) : Fan (fun r : ℤ =>
    AddCommGrpCat.of (Cochain L (physicalRow K r) (n - r))) :=
  Fan.mk ((rowHomProductTotal K L).X n) (rowHomTotalπ K L n)

/-- The Fubini lift uses native totalDesc and the actual equality beta+r=n. -/
def rowHomTotalLift (n : ℤ) (s : Fan (fun r : ℤ =>
    AddCommGrpCat.of (Cochain L (physicalRow K r) (n - r)))) :
    s.pt ⟶ (rowHomProductTotal K L).X n :=
  ((rowHomDual K L).totalDesc (c₁₂ := ComplexShape.down ℤ)
    (fun β r h => (s.π.app ⟨r⟩ ≫
      (HomologicalComplex.XIsoOfEq (CochainComplex.HomComplex L (physicalRow K r))
        (show n - r = β by change β + r = n at h; omega)).hom).op)).unop

lemma rowHomTotalLift_π (n : ℤ) (s : Fan (fun r : ℤ =>
    AddCommGrpCat.of (Cochain L (physicalRow K r) (n - r)))) (r : ℤ) :
    rowHomTotalLift K L n s ≫ rowHomTotalπ K L n r = s.π.app ⟨r⟩ := by
  have h := (rowHomDual K L).ι_totalDesc (c₁₂ := ComplexShape.down ℤ)
    (f := fun β r hβ => (s.π.app ⟨r⟩ ≫
      (HomologicalComplex.XIsoOfEq (CochainComplex.HomComplex L (physicalRow K r))
        (show n - r = β by change β + r = n at hβ; omega)).hom).op)
    (n - r) r (by change n - r + r = n; omega)
  have hu := congrArg Quiver.Hom.unop h
  simp only [unop_comp, Quiver.Hom.unop_op, HomologicalComplex.XIsoOfEq,
    eqToIso_refl, Iso.refl_hom, Category.comp_id] at hu
  exact hu

/-- This is an earned limit fan, not a supplied product comparison. -/
def rowHomTotalFanIsLimit (n : ℤ) : IsLimit (rowHomTotalFan K L n) where
  lift s := rowHomTotalLift K L n s
  fac s j := by
    rcases j with ⟨r⟩
    exact rowHomTotalLift_π K L n s r
  uniq s f h := by
    apply Quiver.Hom.op_inj
    apply HomologicalComplex₂.total.hom_ext
    intro β r hβ
    have heq : β = n - r := by change β + r = n at hβ; omega
    subst β
    apply Quiver.Hom.unop_inj
    exact (h ⟨r⟩).trans (rowHomTotalLift_π K L n s r).symm

def rowFamilyEval (n r : ℤ) : AddCommGrpCat.of (rowCochainFamily K L n) ⟶
    AddCommGrpCat.of (Cochain L (physicalRow K r) (n - r)) :=
  AddCommGrpCat.ofHom { toFun := fun w => w r, map_zero' := rfl, map_add' := fun _ _ => rfl }

def rowFamilyFan (n : ℤ) : Fan (fun r : ℤ =>
    AddCommGrpCat.of (Cochain L (physicalRow K r) (n - r))) :=
  Fan.mk (AddCommGrpCat.of (rowCochainFamily K L n)) (rowFamilyEval K L n)

def rowFamilyFanIsLimit (n : ℤ) : IsLimit (rowFamilyFan K L n) where
  lift s := AddCommGrpCat.ofHom
    { toFun := fun a r => (s.π.app ⟨r⟩).hom a
      map_zero' := funext (fun r => (s.π.app ⟨r⟩).hom.map_zero)
      map_add' := fun a b => funext (fun r => (s.π.app ⟨r⟩).hom.map_add a b) }
  fac s j := by
    rcases j with ⟨r⟩
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    rfl
  uniq s f h := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    funext r
    exact congrArg (fun g => g.hom a) (h ⟨r⟩)

/-- Actual product-coordinate/Fubini isomorphism, earned from the two constructed fans. -/
def rowHomFubiniIso (n : ℤ) :
    (rowHomProductTotal K L).X n ≅ AddCommGrpCat.of (rowCochainFamily K L n) :=
  (rowHomTotalFanIsLimit K L n).conePointUniqueUpToIso (rowFamilyFanIsLimit K L n)

lemma rowHomFubiniIso_hom_eval (n r : ℤ) :
    (rowHomFubiniIso K L n).hom ≫ rowFamilyEval K L n r = rowHomTotalπ K L n r :=
  (rowHomTotalFanIsLimit K L n).conePointUniqueUpToIso_hom_comp
    (rowFamilyFanIsLimit K L n) ⟨r⟩

lemma rowHomFubiniIso_inv_π (n r : ℤ) :
    (rowHomFubiniIso K L n).inv ≫ rowHomTotalπ K L n r = rowFamilyEval K L n r :=
  (rowHomTotalFanIsLimit K L n).conePointUniqueUpToIso_inv_comp
    (rowFamilyFanIsLimit K L n) ⟨r⟩

/-- The actual degree isomorphism is the signed cochain equivalence followed by Fubini. -/
def homProductTotalIsoX (n : ℤ) :
    (CochainComplex.HomComplex L (physicalProductTotal K)).X n ≅
      (rowHomProductTotal K L).X n :=
  (homProductTotalCochainEquiv K L n).toAddCommGrpIso ≪≫ (rowHomFubiniIso K L n).symm

lemma homProductTotalIsoX_π (n r : ℤ)
    (z : Cochain L (physicalProductTotal K) n) :
    ((homProductTotalIsoX K L n).hom ≫ rowHomTotalπ K L n r).hom z =
      homProductTotalToRows K L n z r := by
  rw [homProductTotalIsoX, Iso.trans_hom, Iso.symm_hom, Category.assoc, rowHomFubiniIso_inv_π]
  rfl

private lemma hom_unit_smul_apply {A B : AddCommGrpCat.{v}}
    (u : ℤˣ) (f : A ⟶ B) (x : A) : (u • f).hom x = u • f.hom x := by
  calc
    (u • f).hom x = ((u : ℤ) • f).hom x :=
      congrArg (fun g : A ⟶ B => g.hom x) (Units.smul_def u f)
    _ = ((u : ℤ) • f.hom) x :=
      congrArg (fun g : A →+ B => g x) (AddCommGrpCat.hom_zsmul (u : ℤ) f)
    _ = (u : ℤ) • f.hom x := rfl
    _ = u • f.hom x := (Units.smul_def u (f.hom x)).symm

private def rowHomTotalπAt (n r β : ℤ) (hβ : β + r = n) :
    (rowHomProductTotal K L).X n ⟶ AddCommGrpCat.of (Cochain L (physicalRow K r) β) :=
  physicalProductTotalπ (rowHomDual K L) β r n hβ

private lemma rowHomTotalπ_v_of_add_eq (n r β : ℤ) (hβ : β + r = n)
    (z : (rowHomProductTotal K L).X n) (i q : ℤ) (hiq : i + β = q) :
    (((rowHomTotalπAt K L n r β hβ).hom z).v i q hiq) =
      ((rowHomTotalπ K L n r).hom z).v i q (by omega) := by
  have heq : β = n - r := by omega
  subst β
  rfl

/-- The native target differential has the exact unsigned previous-row component. -/
lemma rowHomProductTotal_d_coordinate (n : ℤ)
    (z : (rowHomProductTotal K L).X n) (r : ℤ) :
    (rowHomTotalπ K L (n + 1) r).hom ((rowHomProductTotal K L).d n (n + 1) z) =
      δ (n - r) ((n + 1) - r) ((rowHomTotalπ K L n r).hom z) +
        (n - r + 1).negOnePow •
          (((rowHomTotalπ K L n (r - 1)).hom z).comp
            (Cochain.ofHom (physicalRowStep K r)) (by omega)) := by
  change (rowHomTotalπ K L (n + 1) r).hom
    (((rowHomProductTotal K L).d n (n + 1)).hom z) = _
  have h := physicalProductTotal_d_π (rowHomDual K L) n (n + 1) rfl
    ((n + 1) - r) r (by omega)
  have hm : n - r + 1 = (n + 1) - r := by omega
  let p₁ := rowHomTotalπAt K L (n + 1) r ((n + 1) - r) (by omega)
  let p₀ := rowHomTotalπAt K L n r (((n + 1) - r) - 1) (by omega)
  let pprev := rowHomTotalπAt K L n (r - 1) ((n + 1) - r) (by omega)
  have ht : (rowHomProductTotal K L).d n (n + 1) ≫ p₁ =
      p₀ ≫ (CochainComplex.HomComplex L (physicalRow K r)).d
        (((n + 1) - r) - 1) ((n + 1) - r) +
      ((n + 1) - r).negOnePow •
        (pprev ≫ (CochainComplex.HomComplex.map (𝟙 L) (physicalRowStep K r)).f ((n + 1) - r)) := h
  have hv : p₁.hom (((rowHomProductTotal K L).d n (n + 1)).hom z) =
      δ (((n + 1) - r) - 1) ((n + 1) - r) (p₀.hom z) +
        ((n + 1) - r).negOnePow •
          mapLinear (𝟙 L) (physicalRowStep K r) ((n + 1) - r) (pprev.hom z) := by
    have heval := congrArg
      (fun f : (rowHomProductTotal K L).X n ⟶
        AddCommGrpCat.of (Cochain L (physicalRow K r) ((n + 1) - r)) => f.hom z) ht
    have hs := hom_unit_smul_apply
      (A := (rowHomProductTotal K L).X n)
      (B := AddCommGrpCat.of (Cochain L (physicalRow K r) ((n + 1) - r)))
      ((n + 1) - r).negOnePow
      (pprev ≫ (CochainComplex.HomComplex.map (𝟙 L) (physicalRowStep K r)).f
        ((n + 1) - r)) z
    rw [AddCommGrpCat.hom_add, AddMonoidHom.add_apply, hs] at heval
    simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
      CochainComplex.HomComplex_d_hom_apply, CochainComplex.HomComplex.map_f,
      AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe] using heval
  apply Cochain.ext
  intro i q hiq
  have hx := congrArg (fun w : Cochain L (physicalRow K r) ((n + 1) - r) =>
    w.v i q hiq) hv
  simp only [Cochain.add_v, Cochain.units_smul_v, mapLinear_v,
    HomologicalComplex.id_f, Category.id_comp] at hx
  rw [δ_v (((n + 1) - r) - 1) ((n + 1) - r) (by omega)
    (p₀.hom z) i q hiq (q - 1) (i + 1) rfl rfl] at hx
  dsimp only [p₁, p₀, pprev] at hx
  have hp₁ := rowHomTotalπ_v_of_add_eq K L (n + 1) r ((n + 1) - r) (by omega)
    (((rowHomProductTotal K L).d n (n + 1)).hom z) i q hiq
  have hp₀_left := rowHomTotalπ_v_of_add_eq K L n r (((n + 1) - r) - 1)
    (by omega) z i (q - 1) (by omega)
  have hp₀_right := rowHomTotalπ_v_of_add_eq K L n r (((n + 1) - r) - 1)
    (by omega) z (i + 1) q (by omega)
  have hpprev := rowHomTotalπ_v_of_add_eq K L n (r - 1) ((n + 1) - r)
    (by omega) z i q hiq
  rw [hp₁, hp₀_left, hp₀_right, hpprev] at hx
  simp only [Cochain.add_v, Cochain.units_smul_v]
  rw [δ_v (n - r) ((n + 1) - r) (by omega)
    ((rowHomTotalπ K L n r).hom z) i q hiq (q - 1) (i + 1) rfl rfl]
  have hc := Cochain.comp_v ((rowHomTotalπ K L n (r - 1)).hom z)
    (Cochain.ofHom (physicalRowStep K r))
    (show (n - (r - 1)) + 0 = (n + 1) - r by omega)
    i q q (by omega) (add_zero q)
  simp only [Cochain.ofHom_v] at hc
  rw [hc, hm]
  exact hx

/-- The signed maps commute with native differentials, using the exact coordinate theorem. -/
lemma homProductTotalIsoX_comm (n m : ℤ) (hnm : (ComplexShape.up ℤ).Rel n m) :
    (homProductTotalIsoX K L n).hom ≫ (rowHomProductTotal K L).d n m =
      (CochainComplex.HomComplex L (physicalProductTotal K)).d n m ≫
        (homProductTotalIsoX K L m).hom := by
  have hm : m = n + 1 := hnm.symm
  subst m
  apply (rowHomTotalFanIsLimit K L (n + 1)).hom_ext
  rintro ⟨r⟩
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change (rowHomTotalπ K L (n + 1) r).hom
      ((rowHomProductTotal K L).d n (n + 1) ((homProductTotalIsoX K L n).hom z)) = _
  rw [rowHomProductTotal_d_coordinate]
  change δ (n - r) ((n + 1) - r)
      (((homProductTotalIsoX K L n).hom ≫ rowHomTotalπ K L n r).hom z) +
      (n - r + 1).negOnePow •
        ((((homProductTotalIsoX K L n).hom ≫ rowHomTotalπ K L n (r - 1)).hom z).comp
          (Cochain.ofHom (physicalRowStep K r)) (by omega)) =
    (((homProductTotalIsoX K L (n + 1)).hom ≫ rowHomTotalπ K L (n + 1) r).hom
      (δ n (n + 1) z))
  rw [homProductTotalIsoX_π, homProductTotalIsoX_π, homProductTotalIsoX_π]
  exact (homProductTotalToRows_δ K L n z r).symm

/-- The natural Hom/product-total isomorphism consists of actual native complex morphisms.
Its inverse chain law and inverse identities are supplied by isoOfComponents. -/
def homProductTotalIso :
    CochainComplex.HomComplex L (physicalProductTotal K) ≅ rowHomProductTotal K L :=
  HomologicalComplex.Hom.isoOfComponents (homProductTotalIsoX K L) (homProductTotalIsoX_comm K L)

@[simp]
lemma homProductTotalIso_hom_f (n : ℤ) :
    (homProductTotalIso K L).hom.f n = (homProductTotalIsoX K L n).hom := rfl

@[simp]
lemma homProductTotalIso_inv_f (n : ℤ) :
    (homProductTotalIso K L).inv.f n = (homProductTotalIsoX K L n).inv := rfl

end HomologicalComplex₂


namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K₁ K₂ : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
  [K₁.HasTotal (ComplexShape.down ℤ)] [K₂.HasTotal (ComplexShape.down ℤ)]
variable {L₁ L₂ : CochainComplex C ℤ}

/-- The actual physical row map of a map of opposite bicomplexes. -/
def physicalRowMap (ψ : K₂ ⟶ K₁) (r : ℤ) : physicalRow K₁ r ⟶ physicalRow K₂ r :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map
    (Quiver.Hom.op (((HomologicalComplex₂.flipFunctor Cᵒᵖ
      (ComplexShape.down ℤ) (ComplexShape.down ℤ)).map ψ).f r))

@[simp]
lemma physicalRowMap_f (ψ : K₂ ⟶ K₁) (r q : ℤ) :
    (physicalRowMap ψ r).f q = ((ψ.f q).f r).unop := rfl

lemma physicalRowArrow_naturality (ψ : K₂ ⟶ K₁) (r s : ℤ) :
    physicalRowArrow K₁ r s ≫ physicalRowMap ψ r =
      physicalRowMap ψ s ≫ physicalRowArrow K₂ r s := by
  apply HomologicalComplex.Hom.ext
  funext q
  exact congrArg Quiver.Hom.unop ((ψ.f q).comm r s)

/-- The simultaneous source/target Hom map acts on the actual row-Hom bicomplex. -/
def rowHomDualMap (α : L₂ ⟶ L₁) (ψ : K₂ ⟶ K₁) :
    rowHomDual K₂ L₂ ⟶ rowHomDual K₁ L₁ where
  f β :=
    { f := fun r => ((CochainComplex.HomComplex.map α (physicalRowMap ψ r)).f β).op
      comm' := by
        intro r s _
        apply Quiver.Hom.unop_inj
        have h : CochainComplex.HomComplex.map (𝟙 L₁) (physicalRowArrow K₁ r s) ≫
            CochainComplex.HomComplex.map α (physicalRowMap ψ r) =
          CochainComplex.HomComplex.map α (physicalRowMap ψ s) ≫
            CochainComplex.HomComplex.map (𝟙 L₂) (physicalRowArrow K₂ r s) := by
          rw [CochainComplex.HomComplex.map_comp, CochainComplex.HomComplex.map_comp,
            Category.comp_id, Category.id_comp, physicalRowArrow_naturality]
        exact congrArg (fun f => f.f β) h }
  comm' := by
    intro β β' _
    apply HomologicalComplex.Hom.ext
    funext r
    apply Quiver.Hom.unop_inj
    exact (CochainComplex.HomComplex.map α (physicalRowMap ψ r)).comm β' β |>.symm

/-- Naturality uses the native map of totals, reversed by the native unop functor. -/
def rowHomProductMap (α : L₂ ⟶ L₁) (ψ : K₂ ⟶ K₁) :
    rowHomProductTotal K₁ L₁ ⟶ rowHomProductTotal K₂ L₂ :=
  (HomologicalComplex.unopFunctor AddCommGrpCat.{v} (ComplexShape.down ℤ)).map
    (Quiver.Hom.op (HomologicalComplex₂.total.map (rowHomDualMap α ψ) (ComplexShape.down ℤ)))

lemma rowHomProductMap_π (α : L₂ ⟶ L₁) (ψ : K₂ ⟶ K₁) (n r : ℤ) :
    (rowHomProductMap α ψ).f n ≫ rowHomTotalπ K₂ L₂ n r =
      rowHomTotalπ K₁ L₁ n r ≫
        (CochainComplex.HomComplex.map α (physicalRowMap ψ r)).f (n - r) := by
  have h := HomologicalComplex₂.ιTotal_map (rowHomDual K₂ L₂) (rowHomDual K₁ L₁)
    (rowHomDualMap α ψ) (ComplexShape.down ℤ) (n - r) r n (by change n - r + r = n; omega)
  exact congrArg Quiver.Hom.unop h

/-- The map of the original physical product totals. -/
def physicalProductTotalMap (ψ : K₂ ⟶ K₁) :
    physicalProductTotal K₁ ⟶ physicalProductTotal K₂ :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map
    (Quiver.Hom.op (HomologicalComplex₂.total.map ψ (ComplexShape.down ℤ)))

lemma physicalProductTotalMap_π (ψ : K₂ ⟶ K₁) (q r t : ℤ) (hqr : q + r = t) :
    (physicalProductTotalMap ψ).f t ≫ physicalProductTotalπ K₂ q r t hqr =
      physicalProductTotalπ K₁ q r t hqr ≫ (physicalRowMap ψ r).f q := by
  have h := HomologicalComplex₂.ιTotal_map K₂ K₁ ψ (ComplexShape.down ℤ) q r t
    (by change q + r = t; exact hqr)
  exact congrArg Quiver.Hom.unop h

/-- The complex isomorphism is natural contravariantly in L and covariantly in I.
Every component equality comes from the actual total projection square. -/
theorem homProductTotalIso_naturality (α : L₂ ⟶ L₁) (ψ : K₂ ⟶ K₁) :
    CochainComplex.HomComplex.map α (physicalProductTotalMap ψ) ≫
        (homProductTotalIso K₂ L₂).hom =
      (homProductTotalIso K₁ L₁).hom ≫ rowHomProductMap α ψ := by
  apply HomologicalComplex.Hom.ext
  funext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    homProductTotalIso_hom_f, homProductTotalIso_hom_f]
  apply (rowHomTotalFanIsLimit K₂ L₂ n).hom_ext
  rintro ⟨r⟩
  change ((CochainComplex.HomComplex.map α (physicalProductTotalMap ψ)).f n ≫
      (homProductTotalIsoX K₂ L₂ n).hom) ≫ rowHomTotalπ K₂ L₂ n r =
    ((homProductTotalIsoX K₁ L₁ n).hom ≫ (rowHomProductMap α ψ).f n) ≫
      rowHomTotalπ K₂ L₂ n r
  rw [Category.assoc, Category.assoc, rowHomProductMap_π]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change (((homProductTotalIsoX K₂ L₂ n).hom ≫ rowHomTotalπ K₂ L₂ n r).hom
      (mapLinear α (physicalProductTotalMap ψ) n z)) =
    mapLinear α (physicalRowMap ψ r) (n - r)
      (((homProductTotalIsoX K₁ L₁ n).hom ≫ rowHomTotalπ K₁ L₁ n r).hom z)
  rw [homProductTotalIsoX_π, homProductTotalIsoX_π]
  apply Cochain.ext
  intro i q hiq
  rw [homProductTotalToRows_v K₂ L₂ n
    (mapLinear α (physicalProductTotalMap ψ) n z) r i q hiq (i + n) rfl]
  rw [mapLinear_v, mapLinear_v,
    homProductTotalToRows_v K₁ L₁ n z r i q hiq (i + n) rfl]
  simp only [Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul]
  rw [physicalProductTotalMap_π]

end HomologicalComplex₂
