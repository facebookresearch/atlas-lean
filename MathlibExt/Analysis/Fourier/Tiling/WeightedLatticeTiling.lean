/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Lattice refinements for weighted translational tilings

We prove Theorem 1.6 of Bochen Liu's paper *Periodic structure of translational multi-tilings in
the plane* (arXiv:1809.03440v2). The proof is adapted from this repository's formalization of
Liu's paper in `FormalizedPapers/Analysis/Liu2019/TranslationalMultitilings/LatticeTiling.lean`.
The producer of the original Lean proof is unverified.
-/

namespace MeasureTheory

open Filter Set Module
open scoped Topology BigOperators ENNReal Pointwise

noncomputable section

/-- The translates of `f` by the indexed family `v` sum to some real constant almost everywhere
for product Lebesgue measure. The series converges in the sense of `HasSum`, and each index
contributes separately, including indices with the same translation. -/
@[expose] public def IsWeightedTiling {d : ℕ} {ι : Type*} (f : (Fin d → ℝ) → ℂ)
    (v : ι → Fin d → ℝ) : Prop :=
  ∃ w : ℝ, ∀ᵐ x ∂volume, HasSum (fun i => f (x - v i)) (w : ℂ)

namespace IsWeightedTiling

/-- Reindexing the occurrences by an equivalence preserves weighted translational tiling. -/
public theorem comp_equiv_iff {d : ℕ} {ι κ : Type*} {f : (Fin d → ℝ) → ℂ}
    {v : ι → Fin d → ℝ} (e : κ ≃ ι) :
    IsWeightedTiling f (v ∘ e) ↔ IsWeightedTiling f v := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, hw.mono fun _ hx => e.hasSum_iff.mp hx⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hw.mono fun _ hx => e.hasSum_iff.mpr hx⟩

end IsWeightedTiling

private def integerLattice {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range b)

private lemma integer_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    apply le_antisymm _ Ideal.le_jacobson
    intro x hx
    have hu := Ring.mem_jacobson_iff.mp (by simpa only [Ideal.jacobson_bot] using hx) x
    rcases Int.isUnit_iff.mp hu with h | h
    · simp only [Ideal.mem_bot]
      nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]
  · let := hP
    let : P.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime h
    exact Ideal.jacobson_eq_self_of_isMaximal

private lemma finite_field_of_integer_finiteType (K : Type*) [Field K]
    [hA : Algebra ℤ K] [Algebra.FiniteType ℤ K] : Finite K := by
  have ha : hA = Ring.toIntAlgebra K := Subsingleton.elim _ _
  subst ha
  let := integer_jacobson
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  let P : Ideal ℤ := Ideal.comap (algebraMap ℤ K) ⊥
  have hP : P.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
    (algebraMap ℤ K) (Algebra.isIntegral_def.mp inferInstance) ⊥
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP Int.not_isField
  let : Finite (ℤ ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let φ : ℤ ⧸ P →+* K := Ideal.Quotient.lift P (algebraMap ℤ K) (fun _ hx => hx)
  let : Algebra (ℤ ⧸ P) K := φ.toAlgebra
  let : IsScalarTower ℤ (ℤ ⧸ P) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Module.Finite (ℤ ⧸ P) K := Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ P) K
  exact Module.finite_of_finite (ℤ ⧸ P)

private lemma finite_residue_of_integer_finiteType (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra.FiniteType ℤ R] :
    ∃ P : Ideal R, P.IsMaximal ∧ Finite (R ⧸ P) := by
  obtain ⟨P, hP, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
  let := hP
  let := Ideal.Quotient.field P
  let : Algebra.FiniteType ℤ (R ⧸ P) :=
    Algebra.FiniteType.of_surjective ((Ideal.Quotient.mk P).toIntAlgHom)
      Ideal.Quotient.mk_surjective
  exact ⟨P, hP, finite_field_of_integer_finiteType (R ⧸ P)⟩

private lemma avoid_character_zeros {ι κ : Type*} [Finite ι] [Fintype κ]
    (u : ι → κ → ℂˣ) (c : ι → ℂ)
    (hc : ∀ s : Finset ι, s.Nonempty → ∑ j ∈ s, c j ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ (a : κ → ℤ) (s : Finset ι), s.Nonempty →
      ∑ j ∈ s, c j * ∏ k, (u j k : ℂ) ^ ((m : ℤ) * a k) ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let D : Set ℂ := Set.range c ∪
    Set.range (fun s : Finset ι => (∑ j ∈ s, c j)⁻¹) ∪
    Set.range (fun p : ι × κ => (u p.1 p.2 : ℂ)) ∪
    Set.range (fun p : ι × κ => ((u p.1 p.2)⁻¹ : ℂˣ).val)
  let S := Algebra.adjoin ℤ D
  have hD : D.Finite := by
    exact ((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_range _) |>.union (Set.finite_range _)
  let : Algebra.FiniteType ℤ S := Algebra.FiniteType.adjoin_of_finite hD
  have hC (j : ι) : c j ∈ S :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))
  have hI (s : Finset ι) : (∑ j ∈ s, c j)⁻¹ ∈ S :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨s, rfl⟩)))
  have hU (j : ι) (k : κ) : (u j k : ℂ) ∈ S :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(j, k), rfl⟩))
  have hV (j : ι) (k : κ) : ((u j k)⁻¹ : ℂˣ).val ∈ S :=
    Algebra.subset_adjoin (Or.inr ⟨(j, k), rfl⟩)
  let C (j : ι) : S := ⟨c j, hC j⟩
  let U (j : ι) (k : κ) : Sˣ :=
    { val := ⟨(u j k : ℂ), hU j k⟩
      inv := ⟨((u j k)⁻¹ : ℂˣ).val, hV j k⟩
      val_inv := Subtype.ext (by simp)
      inv_val := Subtype.ext (by simp) }
  obtain ⟨P, hP, hfin⟩ := finite_residue_of_integer_finiteType S
  let := hP
  let := Ideal.Quotient.field P
  let := hfin
  let φ : S →+* S ⧸ P := Ideal.Quotient.mk P
  let m := Nat.card (S ⧸ P)ˣ
  refine ⟨m, Nat.card_pos, ?_⟩
  intro a s hs heq
  have hpow (j : ι) (k : κ) :
      φ ((U j k ^ ((m : ℤ) * a k) : Sˣ).val) = 1 := by
    change ((Units.map φ.toMonoidHom (U j k ^ ((m : ℤ) * a k))) : S ⧸ P) = 1
    rw [map_zpow, zpow_mul, zpow_natCast]
    let : Fintype (S ⧸ P)ˣ := Fintype.ofFinite _
    have h : Units.map φ.toMonoidHom (U j k) ^ m = 1 := by
      simpa only [m, Nat.card_eq_fintype_card] using
        (pow_card_eq_one (x := Units.map φ.toMonoidHom (U j k)))
    rw [h, one_zpow, Units.val_one]
  have hz : ∑ j ∈ s, C j * ∏ k, (U j k ^ ((m : ℤ) * a k) : Sˣ).val = 0 := by
    apply Subtype.val_injective
    change S.val (∑ j ∈ s, C j * ∏ k, (U j k ^ ((m : ℤ) * a k) : Sˣ).val) = S.val 0
    simp only [map_sum, map_mul, map_prod, map_zero]
    change ∑ j ∈ s, c j * ∏ k,
      (S.val : S →+* ℂ) ((U j k ^ ((m : ℤ) * a k) : Sˣ).val) = 0
    have hu (j : ι) (k : κ) (v : ℤ) :
        (S.val : S →+* ℂ) ((U j k ^ v : Sˣ).val) = (u j k : ℂ) ^ v := by
      change ((Units.map S.val.toMonoidHom (U j k ^ v)) : ℂ) = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
      rfl
    simp_rw [hu]
    exact heq
  have himage : φ (∑ j ∈ s, C j) = 0 := by
    have := congrArg φ hz
    simpa only [map_sum, map_mul, map_prod, hpow, Finset.prod_const_one, mul_one, map_zero]
      using this
  have hunit : IsUnit (∑ j ∈ s, C j) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(∑ j ∈ s, c j)⁻¹, hI s⟩, ?_⟩
    apply Subtype.ext
    simpa [C] using mul_inv_cancel₀ (hc s hs)
  exact (hunit.map φ).ne_zero himage

private abbrev LatticeQuotient {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :=
  (Fin d → ℝ) ⧸ (integerLattice b).toAddSubgroup

private def latticeProjection {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    (Fin d → ℝ) →+ LatticeQuotient b :=
  QuotientAddGroup.mk' (integerLattice b).toAddSubgroup

private instance integerLatticeDiscrete {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    DiscreteTopology (integerLattice b) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))

private instance integerLatticeCountable {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Countable (integerLattice b) :=
  inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

private instance integerLatticeGroupCountable {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Countable (integerLattice b).toAddSubgroup := integerLatticeCountable b

private instance integerLatticeOpCountable {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Countable (integerLattice b).toAddSubgroup.op :=
  Countable.of_equiv _ (integerLattice b).toAddSubgroup.equivOp

private instance integerLatticeVAddInvariant {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    VAddInvariantMeasure (integerLattice b) (Fin d → ℝ) volume :=
  inferInstanceAs (VAddInvariantMeasure (integerLattice b).toAddSubgroup (Fin d → ℝ) volume)

private instance integerLatticeGroupDiscrete {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    DiscreteTopology (integerLattice b).toAddSubgroup :=
  integerLatticeDiscrete b

private instance integerLatticeClosed {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    IsClosed ((integerLattice b).toAddSubgroup : Set (Fin d → ℝ)) :=
  AddSubgroup.isClosed_of_discreteTopology

private lemma latticeProjection_continuous {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Continuous (latticeProjection b) := QuotientAddGroup.continuous_mk

private instance latticeQuotientCompact {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    CompactSpace (LatticeQuotient b) := by
  rw [← isCompact_univ_iff]
  have hi : latticeProjection b '' parallelepiped b = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨ZSpan.fract b x,
      ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b x), ?_⟩
    change latticeProjection b (x - (ZSpan.floor b x : Fin d → ℝ)) = latticeProjection b x
    rw [map_sub]
    have hz : latticeProjection b (ZSpan.floor b x) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (ZSpan.floor b x).property
    rw [hz, sub_zero]
  rw [← hi]
  exact b.parallelepiped.isCompact.image QuotientAddGroup.continuous_mk

private def latticeMeasure {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Measure (LatticeQuotient b) :=
  Measure.map (latticeProjection b) (volume.restrict (ZSpan.fundamentalDomain b))

private lemma lattice_fundamental_op {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    IsAddFundamentalDomain (integerLattice b).toAddSubgroup.op
      (ZSpan.fundamentalDomain b) volume := by
  apply IsAddFundamentalDomain.mk' (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet
  intro x
  obtain ⟨l, hl, hu⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  refine ⟨(integerLattice b).toAddSubgroup.equivOp l, ?_, ?_⟩
  · change x + (l : Fin d → ℝ) ∈ _
    simpa only [vadd_eq_add, Submodule.vadd_def, add_comm] using hl
  · intro y hy
    apply (integerLattice b).toAddSubgroup.equivOp.symm.injective
    change (integerLattice b).toAddSubgroup.equivOp.symm y = l
    apply hu
    change x + y.val.unop ∈ _ at hy
    change y.val.unop + x ∈ _
    rwa [add_comm]

private instance latticeMeasureFinite {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    IsFiniteMeasure (latticeMeasure b) := by
  have : IsFiniteMeasure (volume.restrict (ZSpan.fundamentalDomain b)) :=
    ⟨by simp⟩
  exact MeasureTheory.Measure.isFiniteMeasure_map _ _

private instance latticeMeasureHaar {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Measure.IsAddHaarMeasure (latticeMeasure b) := by
  let : HasAddFundamentalDomain (integerLattice b).toAddSubgroup.op (Fin d → ℝ) volume :=
    ⟨⟨_, lattice_fundamental_op b⟩⟩
  let : AddQuotientMeasureEqMeasurePreimage volume (latticeMeasure b) :=
    { addProjection_respects_measure' := fun t ht => by
        change latticeMeasure b = _
        exact (lattice_fundamental_op b).addQuotientMeasure_eq _ ht }
  exact AddQuotientMeasureEqMeasurePreimage.addHaarMeasure_quotient volume

private def latticePeriodization {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℂ) : LatticeQuotient b → ℂ :=
  QuotientAddGroup.automorphize f

private lemma lattice_periodization_apply {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    latticePeriodization b f (latticeProjection b x) =
      ∑' l : integerLattice b, f (x + l) := by
  change (∑' l : (integerLattice b).toAddSubgroup.op, f (l +ᵥ x)) = _
  exact ((integerLattice b).toAddSubgroup.equivOp.tsum_eq
    (fun l => f (l +ᵥ x))).symm

private lemma measurable_lattice_periodization {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) :
    Measurable (latticePeriodization b f) := by
  rw [show Measurable (latticePeriodization b f) ↔
    Measurable (fun x : Fin d → ℝ => latticePeriodization b f (latticeProjection b x))
    from Iff.rfl]
  simp_rw [lattice_periodization_apply]
  exact Measurable.tsum (fun l => hf.comp (measurable_id.add measurable_const))

private lemma integrable_series {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} (F : I → X → ℂ) (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (h : ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ ≠ ∞) :
    Integrable (fun x => ∑' i, F i x) μ ∧
      ∀ᵐ x ∂μ, Summable (fun i => F i x) := by
  have hfinite : ∀ᵐ x ∂μ, ∑' i, ‖F i x‖ₑ < ∞ := by
    apply ae_lt_top' (AEMeasurable.tsum (fun i => (hF i).eNorm))
    rw [lintegral_tsum (fun i => (hF i).eNorm)]
    exact h
  have hs : ∀ᵐ x ∂μ, Summable (fun i => F i x) := by
    filter_upwards [hfinite] with x hx
    exact Summable.of_eNorm hx.ne
  refine ⟨⟨(AEMeasurable.tsum (fun i => (hF i).aemeasurable)).aestronglyMeasurable, ?_⟩, hs⟩
  apply lt_of_le_of_lt (lintegral_mono (fun _ => eNorm_tsum_le_tsum_eNorm))
  rw [lintegral_tsum (fun i => (hF i).eNorm), lt_top_iff_ne_top]
  exact h

private lemma integrable_lattice_periodization {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (hm : Measurable f) :
    Integrable (latticePeriodization b f) (latticeMeasure b) := by
  rw [latticeMeasure, integrable_map_measure (measurable_lattice_periodization b hm).aestronglyMeasurable
    (latticeProjection_continuous b).measurable.aemeasurable]
  change Integrable (fun x => latticePeriodization b f (latticeProjection b x)) _
  simp_rw [lattice_periodization_apply]
  apply (integrable_series (I := integerLattice b) _ (fun l => (hf.1.comp_measurePreserving
    (measurePreserving_add_right volume (l : Fin d → ℝ))).restrict) ?_).1
  have h := (lattice_fundamental_op b).lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)
  rw [← (integerLattice b).toAddSubgroup.equivOp.tsum_eq] at h
  exact h.symm ▸ hf.2.ne

private lemma unfold_lattice_integral {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (hm : Measurable f) :
    ∫ x, f x = ∫ q, latticePeriodization b f q ∂latticeMeasure b := by
  exact QuotientAddGroup.integral_eq_integral_automorphize (lattice_fundamental_op b)
    hf (measurable_lattice_periodization b hm).aestronglyMeasurable

private def coordinateProjection {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    (Fin d → ℝ) →+ UnitAddTorus (Fin d) where
  toFun x i := (b.equivFun x i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private lemma coordinateProjection_ker {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    (coordinateProjection b).ker = (integerLattice b).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_ker, coordinateProjection, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, funext_iff, Pi.zero_apply]
  rw [Submodule.mem_toAddSubgroup, integerLattice, b.mem_span_iff_repr_mem ℤ]
  apply forall_congr'
  intro i
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one,
    Basis.equivFun_apply, eq_intCast, Set.mem_range]

private def latticeCoordinates {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    LatticeQuotient b →+ UnitAddTorus (Fin d) :=
  QuotientAddGroup.lift _ (coordinateProjection b) (coordinateProjection_ker b).symm.le

private lemma latticeCoordinates_continuous {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Continuous (latticeCoordinates b) := by
  apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  change Continuous (coordinateProjection b)
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_apply i).comp b.equivFunL.continuous)

private lemma latticeCoordinates_injective {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    Function.Injective (latticeCoordinates b) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  apply QuotientAddGroup.eq.mpr
  rw [← coordinateProjection_ker, AddMonoidHom.mem_ker, map_add, map_neg]
  change - latticeCoordinates b (x : LatticeQuotient b) +
    latticeCoordinates b (y : LatticeQuotient b) = 0
  rw [hxy, neg_add_cancel]

private def torusCharacter {d : ℕ} (a : Fin d → ℤ) : AddChar (UnitAddTorus (Fin d)) Circle where
  toFun x := ∏ i, AddCircle.toCircle (a i • x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

private lemma torusCharacter_coe {d : ℕ} (a : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    (torusCharacter a x : ℂ) = UnitAddTorus.mFourier a x := by
  change Circle.coeHom (∏ i, AddCircle.toCircle (a i • x i)) = _
  rw [map_prod]
  rfl

private def latticeCharacter {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (a : Fin d → ℤ) : AddChar (LatticeQuotient b) Circle :=
  (torusCharacter a).compAddMonoidHom (latticeCoordinates b)

private def latticeMonomial {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (a : Fin d → ℤ) : C(LatticeQuotient b, ℂ) :=
  (UnitAddTorus.mFourier a).comp ⟨latticeCoordinates b, latticeCoordinates_continuous b⟩

private lemma latticeMonomial_apply {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (a : Fin d → ℤ) (x : LatticeQuotient b) :
    latticeMonomial b a x = (latticeCharacter b a x : ℂ) :=
  (torusCharacter_coe a _).symm

private lemma latticeCharacter_continuous {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (a : Fin d → ℤ) : Continuous (latticeCharacter b a) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x => (latticeCharacter b a x : ℂ))
  simp_rw [← latticeMonomial_apply]
  exact (latticeMonomial b a).continuous

private lemma latticeMonomial_zero {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    latticeMonomial b 0 = 1 := by
  ext x
  simp [latticeMonomial, UnitAddTorus.mFourier_zero]

private lemma latticeMonomial_add {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (a c : Fin d → ℤ) : latticeMonomial b (a + c) = latticeMonomial b a * latticeMonomial b c := by
  ext x
  exact UnitAddTorus.mFourier_add (m := a) (n := c) (x := latticeCoordinates b x)

private lemma latticeMonomial_neg {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (a : Fin d → ℤ) : latticeMonomial b (-a) = star (latticeMonomial b a) := by
  ext x
  exact UnitAddTorus.mFourier_neg (n := a) (x := latticeCoordinates b x)

private def latticeFourierAlgebra {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    StarSubalgebra ℂ C(LatticeQuotient b, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (latticeMonomial b))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range (latticeMonomial b)) ≤
      star (Algebra.adjoin ℂ (Set.range (latticeMonomial b)))
    apply Algebra.adjoin_le
    rintro _ ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨-a, latticeMonomial_neg b a⟩

private lemma latticeFourierAlgebra_span {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    (latticeFourierAlgebra b).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (latticeMonomial b)) := by
  apply Algebra.adjoin_eq_span_of_subset
  apply Set.Subset.trans _ Submodule.subset_span
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨0, latticeMonomial_zero b⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, rfl⟩ := ihx
    obtain ⟨c, rfl⟩ := ihy
    exact ⟨a + c, latticeMonomial_add b a c⟩

private lemma latticeFourierAlgebra_separates {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    (latticeFourierAlgebra b).SeparatesPoints := by
  classical
  intro x y hxy
  have h : latticeCoordinates b x ≠ latticeCoordinates b y :=
    fun h => hxy (latticeCoordinates_injective b h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨_, ⟨latticeMonomial b (Pi.single i 1), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩, ?_⟩
  change UnitAddTorus.mFourier (Pi.single i 1) (latticeCoordinates b x) ≠
    UnitAddTorus.mFourier (Pi.single i 1) (latticeCoordinates b y)
  rw [UnitAddTorus.mFourier_single, UnitAddTorus.mFourier_single, fourier_one, fourier_one]
  intro he
  exact hi (AddCircle.injective_toCircle one_ne_zero (Subtype.coe_injective he))

private lemma latticeMonomial_dense {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    (Submodule.span ℂ (Set.range (latticeMonomial b))).topologicalClosure = ⊤ := by
  rw [← latticeFourierAlgebra_span]
  exact congrArg (fun S : StarSubalgebra ℂ C(LatticeQuotient b, ℂ) => S.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (latticeFourierAlgebra b) (latticeFourierAlgebra_separates b))

private lemma continuous_integral_pairing {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {F : X → ℂ}
    (hF : Integrable F μ) :
    Continuous (fun g : C(X, ℂ) => ∫ x, g x * F x ∂μ) := by
  let T : C(X, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ x, g x * F x ∂μ
      map_add' := fun g h => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (hF.bdd_mul g.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall g.norm_coe_le_norm))
          (hF.bdd_mul h.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall h.norm_coe_le_norm))
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          integral_const_mul] }
  apply (T.mkContinuous (∫ x, ‖F x‖ ∂μ) ?_).continuous
  intro g
  calc
    ‖T g‖ ≤ ∫ x, ‖g x * F x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖g‖ * ‖F x‖ ∂μ := by
      apply integral_mono
        (hF.bdd_mul g.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall g.norm_coe_le_norm)).norm (hF.norm.const_mul _)
      intro x
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _)
    _ = (∫ x, ‖F x‖ ∂μ) * ‖g‖ := by rw [integral_const_mul, mul_comm]

private lemma integrable_eq_zero_of_continuous_pairings {X : Type*}
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {F : X → ℂ}
    (hF : Integrable F μ) (h : ∀ g : C(X, ℂ), ∫ x, g x * F x ∂μ = 0) :
    F =ᵐ[μ] 0 := by
  let := TopologicalSpace.metrizableSpaceMetric X
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hF
  intro s hs
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let g (n : ℕ) : C(X, ℂ) :=
    ⟨fun x => (thickenedIndicator (hu n) s x : ℝ),
      Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp (thickenedIndicator (hu n) s).continuous)⟩
  have hg (n : ℕ) (x : X) : ‖g n x‖ ≤ 1 := by
    change ‖((thickenedIndicator (hu n) s x : ℝ) : ℂ)‖ ≤ 1
    simpa only [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      ← NNReal.coe_one, NNReal.coe_le_coe] using thickenedIndicator_le_one (hu n) s x
  have ht : Tendsto (fun n => ∫ x, g n x * F x ∂μ) atTop (𝓝 (∫ x in s, F x ∂μ)) := by
    rw [← integral_indicator hs.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun n => (g n).continuous.aestronglyMeasurable.mul hF.1) hF.norm
    · intro n
      filter_upwards with x
      dsimp only [Pi.mul_apply]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg n x)
    · filter_upwards with x
      have he := (tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hu hlim s)) x
      have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (NNReal.continuous_coe.continuousAt.tendsto.comp he)).mul_const (F x)
      convert hc using 1
      · rfl
      · simp only [hs.closure_eq]
        by_cases hx : x ∈ s <;> simp [hx]
  have hz : (0 : ℂ) = ∫ x in s, F x ∂μ :=
    tendsto_nhds_unique tendsto_const_nhds (by simpa only [h] using ht)
  exact hz.symm

private lemma lattice_coefficients_unique {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    {F : LatticeQuotient b → ℂ} (hF : Integrable F (latticeMeasure b))
    (h : ∀ a : Fin d → ℤ, ∫ x, latticeMonomial b a x * F x ∂latticeMeasure b = 0) :
    F =ᵐ[latticeMeasure b] 0 := by
  apply integrable_eq_zero_of_continuous_pairings hF
  let T : Submodule ℂ C(LatticeQuotient b, ℂ) :=
    { carrier := {g | ∫ x, g x * F x ∂latticeMeasure b = 0}
      zero_mem' := by simp
      add_mem' := by
        intro g k hg hk
        change (∫ x, (g + k) x * F x ∂latticeMeasure b) = 0
        simp only [ContinuousMap.add_apply, add_mul]
        rw [integral_add, hg, hk, add_zero]
        · exact hF.bdd_mul g.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall g.norm_coe_le_norm)
        · exact hF.bdd_mul k.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall k.norm_coe_le_norm)
      smul_mem' := by
        intro c g hg
        change (∫ x, g x * F x ∂latticeMeasure b) = 0 at hg
        change (∫ x, (c • g) x * F x ∂latticeMeasure b) = 0
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hg,
          mul_zero] }
  have ht : IsClosed (T : Set C(LatticeQuotient b, ℂ)) :=
    isClosed_eq (continuous_integral_pairing hF) continuous_const
  have hs : Submodule.span ℂ (Set.range (latticeMonomial b)) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact h a
  have hh := (Submodule.span ℂ (Set.range (latticeMonomial b))).topologicalClosure_minimal hs ht
  rw [latticeMonomial_dense] at hh
  exact fun g => hh (Submodule.mem_top)

private lemma finite_lattice_translates {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {g : (Fin d → ℝ) → ℂ}
    (hg : HasCompactSupport g) {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    {l : integerLattice b | ∃ x ∈ K, g (x + l) ≠ 0}.Finite := by
  have hs := ZSpan.setFinite_inter b ((hg.prod hK).image (continuous_fst.sub continuous_snd)).isBounded
  have ht : {l : integerLattice b | (l : Fin d → ℝ) ∈ tsupport g - K}.Finite := by
    refine (hs.preimage Subtype.val_injective.injOn).subset ?_
    intro l hl
    obtain ⟨y, hy, x, hx, h⟩ := hl
    exact ⟨⟨(y, x), ⟨hy, hx⟩, h⟩, l.property⟩
  apply ht.subset
  rintro l ⟨x, hx, hgl⟩
  exact ⟨x + l, subset_closure hgl, x, hx, by abel_nf⟩

private lemma continuous_lattice_periodization {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {g : (Fin d → ℝ) → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous (latticePeriodization b g) := by
  classical
  apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  change Continuous (fun x => latticePeriodization b g (latticeProjection b x))
  simp_rw [lattice_periodization_apply]
  apply continuous_iff_continuousAt.mpr
  intro x
  let K := Metric.closedBall x 1
  let s := (finite_lattice_translates b hc (K := K) (isCompact_closedBall x 1)).toFinset
  have he : ∀ᶠ y in 𝓝 x,
      (∑' l : integerLattice b, g (y + l)) = ∑ l ∈ s, g (y + l) := by
    filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
    apply tsum_eq_sum
    intro l hl
    by_contra hne
    exact hl ((Set.Finite.mem_toFinset _).mpr ⟨y, hy, hne⟩)
  exact (Continuous.continuousAt (by fun_prop : Continuous
    (fun y => ∑ l ∈ s, g (y + (l : Fin d → ℝ))))).congr_of_eventuallyEq he

private lemma summable_lattice_compact {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {g : (Fin d → ℝ) → ℂ}
    (hc : HasCompactSupport g) (x : Fin d → ℝ) :
    Summable (fun l : integerLattice b => g (x + l)) := by
  apply summable_of_hasFiniteSupport
  apply (finite_lattice_translates b hc (isCompact_singleton (x := x))).subset
  intro l hl
  exact ⟨x, Set.mem_singleton x, hl⟩

private def periodizedContinuous {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℂ) (hg : Continuous g) (hc : HasCompactSupport g) :
    C(LatticeQuotient b, ℂ) :=
  ⟨latticePeriodization b g, continuous_lattice_periodization b hg hc⟩

private lemma circle_character_integrable_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) (χ : X → Circle)
    (hχ : Measurable χ) : Integrable (fun x => (χ x : ℂ) * f x) μ :=
  hf.bdd_mul (hχ.subtype_coe.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun _ => (Circle.norm_coe _).le))

private def characterIntegral {d : ℕ} (f : (Fin d → ℝ) → ℂ)
    (χ : AddChar (Fin d → ℝ) Circle) : ℂ :=
  ∫ x, (χ x : ℂ) * f x

private def liftedLatticeCharacter {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (a : Fin d → ℤ) : AddChar (Fin d → ℝ) Circle :=
  (latticeCharacter b a).compAddMonoidHom (latticeProjection b)

private def descendedCharacter {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (χ : AddChar (Fin d → ℝ) Circle)
    (hχ : ∀ l : integerLattice b, χ l = 1) : AddChar (LatticeQuotient b) Circle :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift (integerLattice b).toAddSubgroup χ.toAddMonoidHom
      (fun x hx => hχ ⟨x, hx⟩))

private lemma descendedCharacter_continuous {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (χ : AddChar (Fin d → ℝ) Circle) (hc : Continuous χ)
    (hχ : ∀ l : integerLattice b, χ l = 1) :
    Continuous (descendedCharacter b χ hχ) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hc

private lemma character_periodization_integral {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (χ : AddChar (LatticeQuotient b) Circle) (hc : Continuous χ)
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f) :
    (∫ q, (χ q : ℂ) * latticePeriodization b f q ∂latticeMeasure b) =
      characterIntegral f (χ.compAddMonoidHom (latticeProjection b)) := by
  have he : latticePeriodization b (fun x => (χ (latticeProjection b x) : ℂ) * f x) =
      fun q => (χ q : ℂ) * latticePeriodization b f q := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change latticePeriodization b _ (latticeProjection b x) =
      (χ (latticeProjection b x) : ℂ) * latticePeriodization b f (latticeProjection b x)
    simp_rw [lattice_periodization_apply, map_add]
    have hl (l : integerLattice b) : latticeProjection b l = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr l.property
    simp_rw [hl, add_zero, tsum_mul_left]
  rw [← he]
  exact (unfold_lattice_integral b
    (circle_character_integrable_mul hf _ (hc.comp (latticeProjection_continuous b)).measurable)
    ((hc.comp (latticeProjection_continuous b)).measurable.subtype_coe.mul hm)).symm

private lemma integral_character_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddLeftInvariant]
    (χ : AddChar G Circle) {x : G} (hx : χ x ≠ 1) :
    ∫ y, (χ y : ℂ) ∂μ = 0 := by
  have he := integral_add_left_eq_self (μ := μ) (fun y => (χ y : ℂ)) x
  simp only [χ.map_add_eq_mul, Circle.coe_mul, integral_const_mul] at he
  have hne : (χ x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hx (Subtype.coe_injective h))
  apply (mul_eq_zero.mp (show ((χ x : ℂ) - 1) * (∫ y, (χ y : ℂ) ∂μ) = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left hne

private lemma character_integral_shift {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddLeftInvariant] (χ : AddChar G Circle)
    (F : G → ℂ) (z : G) :
    (∫ q, (χ q : ℂ) * F (q - z) ∂μ) =
      (χ z : ℂ) * ∫ q, (χ q : ℂ) * F q ∂μ := by
  have he := integral_add_left_eq_self (μ := μ)
    (fun q => (χ q : ℂ) * F (q - z)) z
  simpa only [χ.map_add_eq_mul, Circle.coe_mul, add_sub_cancel_left, mul_assoc,
    integral_const_mul] using he.symm

private def compactHaar (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

private instance compactHaarIsHaar (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    (compactHaar G).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

private instance compactHaarIsProbability (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (compactHaar G) where
  measure_univ := by
    exact Measure.addHaarMeasure_self (K₀ := ⊤)

private lemma latticeMeasure_normalized {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    latticeMeasure b = latticeMeasure b Set.univ • compactHaar (LatticeQuotient b) := by
  exact Measure.addHaarMeasure_unique (latticeMeasure b) ⊤

private lemma latticeMeasure_mass_pos {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    0 < (latticeMeasure b).real Set.univ := by
  exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)

private lemma compactHaar_lattice_integral {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (F : LatticeQuotient b → ℂ) :
    (∫ q, F q ∂compactHaar (LatticeQuotient b)) =
      ((latticeMeasure b).real Set.univ : ℂ)⁻¹ * ∫ q, F q ∂latticeMeasure b := by
  have he : (∫ q, F q ∂latticeMeasure b) =
      (latticeMeasure b).real Set.univ • ∫ q, F q ∂compactHaar (LatticeQuotient b) := by
    rw [latticeMeasure_normalized b, integral_smul_measure]
    simp only [Measure.real, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [he]
  change _ = _⁻¹ * (((latticeMeasure b).real Set.univ : ℂ) * _)
  rw [← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.mpr (latticeMeasure_mass_pos b).ne'

private def diagonalProjection {d n : ℕ} (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) :
    (Fin d → ℝ) →+ ((i : Fin n) → LatticeQuotient (b i)) :=
  AddMonoidHom.pi (fun i => latticeProjection (b i))

private def commonCompactGroup {d n : ℕ} (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) :
    AddSubgroup ((i : Fin n) → LatticeQuotient (b i)) :=
  (diagonalProjection b).range.topologicalClosure

private instance commonCompactGroupCompact {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) :
    CompactSpace (commonCompactGroup b) :=
  isCompact_iff_compactSpace.mp (isClosed_closure.isCompact)

private instance commonCompactGroupMeasurable {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) :
    MeasurableSpace (commonCompactGroup b) := borel _

private instance commonCompactGroupBorel {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) :
    BorelSpace (commonCompactGroup b) := ⟨rfl⟩

private def diagonalLift {d n : ℕ} (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) :
    (Fin d → ℝ) →+ commonCompactGroup b :=
  (diagonalProjection b).codRestrict _ (fun x => subset_closure ⟨x, rfl⟩)

private lemma diagonalLift_dense {d n : ℕ} (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) :
    DenseRange (diagonalLift b) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact Set.Subset.rfl

private def commonProjection {d n : ℕ} (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ))
    (i : Fin n) : commonCompactGroup b →+ LatticeQuotient (b i) :=
  (Pi.evalAddMonoidHom _ i).comp (commonCompactGroup b).subtype

private lemma commonProjection_continuous {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i : Fin n) :
    Continuous (commonProjection b i) := (continuous_apply i).comp continuous_subtype_val

private lemma commonProjection_surjective {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i : Fin n) :
    Function.Surjective (commonProjection b i) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨diagonalLift b x, rfl⟩

private lemma commonProjection_integral {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i : Fin n)
    (F : LatticeQuotient (b i) → ℂ) (hm : Measurable F) :
    (∫ q, F (commonProjection b i q) ∂compactHaar (commonCompactGroup b)) =
      (((latticeMeasure (b i)).real Set.univ : ℂ)⁻¹) * ∫ q, F q ∂latticeMeasure (b i) := by
  rw [← compactHaar_lattice_integral]
  have hp := (AddMonoidHom.measurePreserving (commonProjection_continuous b i)
    (commonProjection_surjective b i) (by simp : compactHaar (commonCompactGroup b) Set.univ =
      compactHaar (LatticeQuotient (b i)) Set.univ))
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm

private def commonCharacter {d n : ℕ} (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ))
    (i : Fin n) (a : Fin d → ℤ) : AddChar (commonCompactGroup b) Circle :=
  (latticeCharacter (b i) a).compAddMonoidHom (commonProjection b i)

private lemma commonCharacter_continuous {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i : Fin n) (a : Fin d → ℤ) :
    Continuous (commonCharacter b i a) :=
  (latticeCharacter_continuous (b i) a).comp (commonProjection_continuous b i)

private lemma commonCharacter_factor {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i j : Fin n) (a : Fin d → ℤ)
    (hχ : ∀ l : integerLattice (b j), liftedLatticeCharacter (b i) a l = 1) :
    commonCharacter b i a =
      (descendedCharacter (b j) (liftedLatticeCharacter (b i) a) hχ).compAddMonoidHom
        (commonProjection b j) := by
  apply AddChar.ext
  have hc := (commonCharacter_continuous b i a)
  have hd := (descendedCharacter_continuous (b j) (liftedLatticeCharacter (b i) a)
    ((latticeCharacter_continuous (b i) a).comp (latticeProjection_continuous (b i))) hχ).comp
      (commonProjection_continuous b j)
  exact congrFun ((diagonalLift_dense b).equalizer hc hd rfl)

open Classical in
private lemma commonCharacter_integral_component {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i j : Fin n) (a : Fin d → ℤ)
    (F : C(LatticeQuotient (b j), ℂ)) :
    (∫ q, (commonCharacter b i a q : ℂ) * F (commonProjection b j q)
      ∂compactHaar (commonCompactGroup b)) =
      if hχ : ∀ l : integerLattice (b j), liftedLatticeCharacter (b i) a l = 1 then
        (((latticeMeasure (b j)).real Set.univ : ℂ)⁻¹) *
          ∫ q, (descendedCharacter (b j) (liftedLatticeCharacter (b i) a) hχ q : ℂ) * F q
            ∂latticeMeasure (b j)
      else 0 := by
  classical
  split_ifs with hχ
  · rw [commonCharacter_factor b i j a hχ]
    have hc := descendedCharacter_continuous (b j) (liftedLatticeCharacter (b i) a)
      ((latticeCharacter_continuous (b i) a).comp (latticeProjection_continuous (b i))) hχ
    exact commonProjection_integral b j _ (hc.subtype_val.mul F.continuous).measurable
  · obtain ⟨l, hl⟩ := not_forall.mp hχ
    let q := diagonalLift b (l : Fin d → ℝ)
    have hz : commonProjection b j q = 0 := (QuotientAddGroup.eq_zero_iff _).mpr l.property
    have he := integral_add_left_eq_self (μ := compactHaar (commonCompactGroup b))
      (fun r => (commonCharacter b i a r : ℂ) * F (commonProjection b j r)) q
    simp only [AddChar.map_add_eq_mul, Circle.coe_mul, map_add, hz, zero_add, mul_assoc,
      integral_const_mul] at he
    have hne : (commonCharacter b i a q : ℂ) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro hh
      exact hl (Subtype.coe_injective hh)
    exact (mul_eq_zero.mp (show ((commonCharacter b i a q : ℂ) - 1) *
      (∫ r, (commonCharacter b i a r : ℂ) * F (commonProjection b j r)
        ∂compactHaar (commonCompactGroup b)) = 0 by
        rw [sub_mul, one_mul, he, sub_self])).resolve_left hne

private def quotientSmoothing {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℂ) (G : C(LatticeQuotient b, ℂ))
    (q : LatticeQuotient b) : ℂ :=
  ∫ y, f y * G (q - latticeProjection b y)

private lemma quotientSmoothing_integrable {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (G : C(LatticeQuotient b, ℂ)) (q : LatticeQuotient b) :
    Integrable (fun y => f y * G (q - latticeProjection b y)) :=
  hf.mul_bdd
    (G.continuous.comp (continuous_const.sub (latticeProjection_continuous b))).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => G.norm_coe_le_norm _))

private lemma quotientSmoothing_continuous {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (G : C(LatticeQuotient b, ℂ)) :
    Continuous (quotientSmoothing b f G) := by
  apply continuous_of_dominated
    (fun q => (quotientSmoothing_integrable b hf G q).1)
    (fun q => Filter.Eventually.of_forall (fun y => ?_)) (hf.norm.mul_const ‖G‖)
    (Filter.Eventually.of_forall (fun y => by fun_prop))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (G.norm_coe_le_norm _) (norm_nonneg _)

private lemma quotientSmoothing_coefficient {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (hm : Measurable f)
    (G : C(LatticeQuotient b, ℂ)) (χ : AddChar (LatticeQuotient b) Circle)
    (hc : Continuous χ) :
    (∫ q, (χ q : ℂ) * quotientSmoothing b f G q ∂latticeMeasure b) =
      characterIntegral f (χ.compAddMonoidHom (latticeProjection b)) *
        ∫ q, (χ q : ℂ) * G q ∂latticeMeasure b := by
  have hint : Integrable (fun p : LatticeQuotient b × (Fin d → ℝ) =>
      (χ p.1 : ℂ) * (f p.2 * G (p.1 - latticeProjection b p.2)))
      ((latticeMeasure b).prod volume) := by
    have hm' : Measurable (fun p : LatticeQuotient b × (Fin d → ℝ) =>
        (χ p.1 : ℂ) * (f p.2 * G (p.1 - latticeProjection b p.2))) :=
      ((hc.subtype_val.comp continuous_fst).measurable.mul
        ((hm.comp measurable_snd).mul
          (G.continuous.comp (continuous_fst.sub
            ((latticeProjection_continuous b).comp continuous_snd))).measurable))
    apply ((hf.norm.comp_snd (latticeMeasure b)).mul_const ‖G‖).mono' hm'.aestronglyMeasurable
    filter_upwards with p
    simp only [norm_mul, Circle.norm_coe, one_mul]
    exact mul_le_mul_of_nonneg_left (G.norm_coe_le_norm _) (norm_nonneg _)
  unfold quotientSmoothing
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hint]
  have hi (y : Fin d → ℝ) :
      (∫ q, (χ q : ℂ) * (f y * G (q - latticeProjection b y)) ∂latticeMeasure b) =
      ((χ (latticeProjection b y) : ℂ) * f y) *
        ∫ q, (χ q : ℂ) * G q ∂latticeMeasure b := by
    simp_rw [mul_left_comm (χ _ : ℂ) (f y)]
    rw [integral_const_mul, character_integral_shift]
    ring
  simp_rw [hi, integral_mul_const, integral_const_mul]
  rfl

private lemma tsum_enorm_eq_ofReal_norm {I : Type*} {v : I → ℂ} (hv : Summable v) :
    ∑' i, ‖v i‖ₑ = ENNReal.ofReal (∑' i, ‖v i‖) := by
  simpa only [ofReal_norm] using
    (ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (v i)) hv.norm).symm

private lemma lattice_kernel_norm_bound {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {g : (Fin d → ℝ) → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, ∑' l : integerLattice b, ‖g (x + l)‖ₑ ≤ C := by
  let g' : (Fin d → ℝ) → ℂ := fun x => (‖g x‖ : ℂ)
  have hg' : Continuous g' := Complex.continuous_ofReal.comp hg.norm
  have hc' : HasCompactSupport g' := hc.norm.comp_left Complex.ofReal_zero
  let G := periodizedContinuous b g' hg' hc'
  refine ⟨ENNReal.ofReal ‖G‖, ENNReal.ofReal_ne_top, ?_⟩
  intro x
  have he : G (latticeProjection b x) = ((∑' l : integerLattice b, ‖g (x + l)‖ : ℝ) : ℂ) := by
    change latticePeriodization b g' (latticeProjection b x) = _
    rw [lattice_periodization_apply, Complex.ofReal_tsum]
  rw [tsum_enorm_eq_ofReal_norm (summable_lattice_compact b hc x)]
  apply ENNReal.ofReal_le_ofReal
  have hnon : 0 ≤ ∑' l : integerLattice b, ‖g (x + l)‖ := tsum_nonneg (fun _ => norm_nonneg _)
  simpa only [he, Complex.norm_real, Real.norm_of_nonneg hnon] using G.norm_coe_le_norm
    (latticeProjection b x)

private lemma lattice_kernel_fubini_bound {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f g : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (hm : Measurable f) (hg : Continuous g) (hc : HasCompactSupport g)
    (t : Fin d → ℝ) :
    ∑' l : integerLattice b, ∫⁻ y, ‖f y * g (t - y + l)‖ₑ ≠ ∞ := by
  obtain ⟨C, hC, hb⟩ := lattice_kernel_norm_bound b hg hc
  have hme (l : integerLattice b) :
      AEMeasurable (fun y => ‖f y * g (t - y + l)‖ₑ) volume :=
    (hm.mul (hg.comp (by fun_prop)).measurable).eNorm.aemeasurable
  rw [← lintegral_tsum hme]
  apply ne_of_lt
  calc
    (∫⁻ y, ∑' l : integerLattice b, ‖f y * g (t - y + l)‖ₑ) ≤
        ∫⁻ y, ‖f y‖ₑ * C := by
      apply lintegral_mono
      intro y
      simp only [eNorm_mul, ENNReal.tsum_mul_left]
      exact mul_le_mul_right (hb (t - y)) _
    _ = (∫⁻ y, ‖f y‖ₑ) * C := lintegral_mul_const C hm.eNorm
    _ < ∞ := ENNReal.mul_lt_top hf.2 (lt_top_iff_ne_top.mpr hC)

private lemma smoothing_unfold {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f g : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (hm : Measurable f) (hg : Continuous g) (hc : HasCompactSupport g)
    (t : Fin d → ℝ) :
    quotientSmoothing b f (periodizedContinuous b g hg hc) (latticeProjection b t) =
      ∫ y, g (t - y) * latticePeriodization b f (latticeProjection b y) := by
  have hme (l : integerLattice b) :
      AEStronglyMeasurable (fun y => f y * g (t - y + l)) volume :=
    (hm.mul (hg.comp (by fun_prop)).measurable).aestronglyMeasurable
  have hb := lattice_kernel_fubini_bound b hf hm hg hc t
  have he (l : integerLattice b) :
      (∫ y, f (y + l) * g (t - y)) = ∫ y, f y * g (t - y + l) := by
    have h := integral_add_right_eq_self (μ := volume)
      (fun y => f y * g (t - y + l)) (l : Fin d → ℝ)
    simpa only [show ∀ y : (Fin d → ℝ), t - (y + l) + l = t - y by intro y; abel] using h
  have heb (l : integerLattice b) :
      (∫⁻ y, ‖f (y + l) * g (t - y)‖ₑ) = ∫⁻ y, ‖f y * g (t - y + l)‖ₑ := by
    have h := lintegral_add_right_eq_self (μ := volume)
      (fun y => ‖f y * g (t - y + l)‖ₑ) (l : Fin d → ℝ)
    simpa only [show ∀ y : (Fin d → ℝ), t - (y + l) + l = t - y by intro y; abel] using h
  unfold quotientSmoothing
  change (∫ y, f y * latticePeriodization b g (latticeProjection b t - latticeProjection b y)) = _
  have hproj (y : Fin d → ℝ) :
      latticeProjection b t - latticeProjection b y = latticeProjection b (t - y) :=
    (map_sub _ _ _).symm
  simp_rw [hproj]
  change (∫ y, f y * latticePeriodization b g (latticeProjection b (t - y))) = _
  simp_rw [lattice_periodization_apply, ← tsum_mul_left]
  rw [integral_tsum hme hb]
  rw [integral_tsum]
  · apply tsum_congr
    intro l
    simpa only [mul_comm] using (he l).symm
  · intro l
    exact ((hg.comp (by fun_prop)).measurable.mul
      (hm.comp (measurable_id.add measurable_const))).aestronglyMeasurable
  · simpa only [mul_comm, heb] using hb

private lemma smoothing_product_integrable {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f g : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (hm : Measurable f) (hg : Continuous g) (hc : HasCompactSupport g)
    (t : Fin d → ℝ) :
    Integrable (fun y => g (t - y) * latticePeriodization b f (latticeProjection b y)) := by
  have hb := lattice_kernel_fubini_bound b hf hm hg hc t
  have heb (l : integerLattice b) :
      (∫⁻ y, ‖g (t - y) * f (y + l)‖ₑ) = ∫⁻ y, ‖f y * g (t - y + l)‖ₑ := by
    have h := lintegral_add_right_eq_self (μ := volume)
      (fun y => ‖f y * g (t - y + l)‖ₑ) (l : Fin d → ℝ)
    simpa only [mul_comm, show ∀ y : (Fin d → ℝ), t - (y + l) + l = t - y by
      intro y; abel] using h
  simp_rw [lattice_periodization_apply, ← tsum_mul_left]
  exact (integrable_series (fun l : integerLattice b => fun y => g (t - y) * f (y + l))
    (fun l => ((hg.comp (by fun_prop)).measurable.mul
      (hm.comp (measurable_id.add measurable_const))).aestronglyMeasurable)
    (by simpa only [heb] using hb)).1

private lemma smoothing_sum_eq {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f g : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f)
    (hg : Continuous g) (hc : HasCompactSupport g) (w : ℂ)
    (ht : ∀ᵐ x ∂volume, ∑ j, latticePeriodization (b j) f (latticeProjection (b j) (x - z j)) = w)
    (x : Fin d → ℝ) :
    ∑ j, quotientSmoothing (b j) f (periodizedContinuous (b j) g hg hc)
      (latticeProjection (b j) (x - z j)) = w * ∫ y, g y := by
  have he (j : Fin n) :
      quotientSmoothing (b j) f (periodizedContinuous (b j) g hg hc)
        (latticeProjection (b j) (x - z j)) =
      ∫ y, g (x - y) * latticePeriodization (b j) f (latticeProjection (b j) (y - z j)) := by
    rw [smoothing_unfold (b j) hf hm hg hc]
    have h := integral_add_right_eq_self (μ := volume)
      (fun y => g (x - y) * latticePeriodization (b j) f (latticeProjection (b j) (y - z j))) (z j)
    simpa only [add_sub_cancel_right,
      show ∀ y : (Fin d → ℝ), x - (y + z j) = x - z j - y by intro y; abel] using h
  have hi (j : Fin n) :
      Integrable (fun y => g (x - y) * latticePeriodization (b j) f (latticeProjection (b j) (y - z j))) := by
    have h := (measurePreserving_sub_right volume (z j)).integrable_comp_of_integrable
      (smoothing_product_integrable (b j) hf hm hg hc (x - z j))
    simpa only [Function.comp_def,
      show ∀ y : (Fin d → ℝ), x - z j - (y - z j) = x - y by intro y; abel] using h
  simp_rw [he]
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j)]
  simp_rw [← Finset.mul_sum]
  rw [integral_congr_ae (ht.mono (fun y hy => congrArg (g (x - y) * ·) hy)), integral_mul_const,
    integral_sub_left_eq_self, mul_comm]

private lemma lifted_character_nontrivial {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    {a : Fin d → ℤ} (ha : a ≠ 0) :
    ∃ x, liftedLatticeCharacter b a x ≠ 1 := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ha
  change a k ≠ 0 at hk
  let r : ℝ := 1 / 2 / (a k : ℝ)
  let x := b.equivFun.symm (Pi.single k r)
  have he : latticeMonomial b a (latticeProjection b x) = -1 := by
    change (∏ l : Fin d, fourier (a l) (coordinateProjection b x l)) = -1
    rw [Finset.prod_eq_single k]
    · have h := fourier_add_half_inv_index hk (T := (1 : ℝ)) zero_lt_one (0 : UnitAddCircle)
      simpa [x, r, coordinateProjection] using h
    · intro l _ hl
      simp [coordinateProjection, x, hl]
    · simp
  refine ⟨x, ?_⟩
  intro h
  have hc := congrArg (fun z : Circle => (z : ℂ)) h
  change (latticeCharacter b a (latticeProjection b x) : ℂ) = 1 at hc
  rw [← latticeMonomial_apply, he] at hc
  have := congrArg Complex.re hc
  norm_num at this

private lemma common_character_nontrivial {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i : Fin n)
    {a : Fin d → ℤ} (ha : a ≠ 0) : ∃ q, commonCharacter b i a q ≠ 1 := by
  obtain ⟨x, hx⟩ := lifted_character_nontrivial (b i) ha
  exact ⟨diagonalLift b x, hx⟩

private def shiftedSmoothing {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℂ) (hf : Integrable f) (G : C(LatticeQuotient b, ℂ))
    (z : Fin d → ℝ) : C(LatticeQuotient b, ℂ) where
  toFun q := quotientSmoothing b f G (q - latticeProjection b z)
  continuous_toFun := (quotientSmoothing_continuous b hf G).comp (continuous_id.sub continuous_const)

open Classical in
private lemma smoothed_component_coefficient {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i j : Fin n) (a : Fin d → ℤ)
    {f g : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f)
    (hg : Continuous g) (hc : HasCompactSupport g) (z : Fin d → ℝ) :
    (∫ q, (commonCharacter b i a q : ℂ) *
      shiftedSmoothing (b j) f hf (periodizedContinuous (b j) g hg hc) z
        (commonProjection b j q) ∂compactHaar (commonCompactGroup b)) =
    (if _hχ : ∀ l : integerLattice (b j), liftedLatticeCharacter (b i) a l = 1 then
      (((latticeMeasure (b j)).real Set.univ : ℂ)⁻¹) *
        (liftedLatticeCharacter (b i) a z : ℂ)
      else 0) * characterIntegral f (liftedLatticeCharacter (b i) a) *
        characterIntegral g (liftedLatticeCharacter (b i) a) := by
  classical
  rw [commonCharacter_integral_component]
  split_ifs with hχ
  · let χ := descendedCharacter (b j) (liftedLatticeCharacter (b i) a) hχ
    have hcont : Continuous χ := descendedCharacter_continuous (b j) _
      ((latticeCharacter_continuous (b i) a).comp (latticeProjection_continuous (b i))) hχ
    have hφ : χ.compAddMonoidHom (latticeProjection (b j)) = liftedLatticeCharacter (b i) a := by
      apply AddChar.ext
      intro x
      rfl
    change _ * (∫ q, (χ q : ℂ) * quotientSmoothing (b j) f _
      (q - latticeProjection (b j) z) ∂latticeMeasure (b j)) = _
    rw [character_integral_shift, quotientSmoothing_coefficient (b j) hf hm _ χ hcont]
    change _ * (_ * (characterIntegral f (χ.compAddMonoidHom _) *
      (∫ q, (χ q : ℂ) * latticePeriodization (b j) g q ∂latticeMeasure (b j)))) = _
    rw [character_periodization_integral (b j) χ hcont
      (hg.integrable_of_hasCompactSupport hc) hg.measurable, hφ]
    change _ * ((liftedLatticeCharacter (b i) a z : ℂ) * (_ * _)) = _
    ring
  · simp

private lemma common_smoothing_sum {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f g : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f)
    (hg : Continuous g) (hc : HasCompactSupport g) (w : ℂ)
    (ht : ∀ᵐ x ∂volume, ∑ j, latticePeriodization (b j) f (latticeProjection (b j) (x - z j)) = w) :
    ∀ q : commonCompactGroup b,
      ∑ j, shiftedSmoothing (b j) f hf (periodizedContinuous (b j) g hg hc) (z j)
        (commonProjection b j q) = w * ∫ y, g y := by
  apply congrFun
  apply (diagonalLift_dense b).equalizer
  · exact continuous_finsetSum _ (fun j _ =>
      (shiftedSmoothing (b j) f hf _ (z j)).continuous.comp (commonProjection_continuous b j))
  · exact continuous_const
  · funext x
    have h := smoothing_sum_eq b z hf hm hg hc w ht x
    change ∑ j, quotientSmoothing (b j) f (periodizedContinuous (b j) g hg hc)
      (latticeProjection (b j) x - latticeProjection (b j) (z j)) = _
    simpa only [map_sub, Function.comp_apply] using h

open Classical in
private lemma tiling_character_equation {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f g : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f)
    (hg : Continuous g) (hc : HasCompactSupport g) (w : ℂ)
    (ht : ∀ᵐ x ∂volume, ∑ j, latticePeriodization (b j) f (latticeProjection (b j) (x - z j)) = w)
    (i : Fin n) (a : Fin d → ℤ) (ha : a ≠ 0) :
    (∑ j, if _hχ : ∀ l : integerLattice (b j), liftedLatticeCharacter (b i) a l = 1 then
      (((latticeMeasure (b j)).real Set.univ : ℂ)⁻¹) *
        (liftedLatticeCharacter (b i) a (z j) : ℂ) else 0) *
      characterIntegral f (liftedLatticeCharacter (b i) a) *
      characterIntegral g (liftedLatticeCharacter (b i) a) = 0 := by
  classical
  simp_rw [Finset.sum_mul, ← smoothed_component_coefficient b i _ a hf hm hg hc]
  rw [← integral_finsetSum Finset.univ]
  · simp_rw [← Finset.mul_sum, common_smoothing_sum b z hf hm hg hc w ht, integral_mul_const]
    obtain ⟨q, hq⟩ := common_character_nontrivial b i ha
    rw [integral_character_zero _ _ hq, zero_mul]
  · intro j _
    have hi := ((commonCharacter_continuous b i a).subtype_val.mul
      ((shiftedSmoothing (b j) f hf (periodizedContinuous (b j) g hg hc) (z j)).continuous.comp
        (commonProjection_continuous b j))).continuousOn.integrableOn_compact
          (μ := compactHaar (commonCompactGroup b)) isCompact_univ
    simpa only [IntegrableOn, Measure.restrict_univ, Pi.mul_def, Function.comp_def] using hi

private lemma character_test_function {d : ℕ} (χ : AddChar (Fin d → ℝ) Circle)
    (hχ : Continuous χ) :
    ∃ g : (Fin d → ℝ) → ℂ, Continuous g ∧ HasCompactSupport g ∧ characterIntegral g χ = 1 := by
  let p : ContDiffBump (0 : Fin d → ℝ) := default
  let h : (Fin d → ℝ) → ℂ := fun x => (p.normed volume x : ℂ)
  have hh : Continuous h := Complex.continuous_ofReal.comp p.continuous_normed
  have hh' : HasCompactSupport h := p.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  let g : (Fin d → ℝ) → ℂ := fun x => (((χ x)⁻¹ : Circle) : ℂ) * h x
  refine ⟨g, hχ.inv.subtype_val.mul hh, hh'.mul_left, ?_⟩
  unfold characterIntegral
  have hmul : (fun x => (χ x : ℂ) * g x) = h := by
    funext x
    change (χ x : ℂ) * ((↑((χ x)⁻¹) : ℂ) * h x) = h x
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  rw [hmul]
  change (∫ x, Complex.ofRealCLM (p.normed volume x)) = 1
  rw [Complex.ofRealCLM.integral_comp_comm p.integrable_normed, p.integral_normed]
  rfl

private lemma lifted_character_product {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (a : Fin d → ℤ) (x : Fin d → ℝ) :
    (liftedLatticeCharacter b a x : ℂ) =
      ∏ k, (AddCircle.toCircle (b.equivFun x k : UnitAddCircle) : ℂ) ^ a k := by
  change Circle.coeHom (∏ k, AddCircle.toCircle (a k • (b.equivFun x k : UnitAddCircle))) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [AddCircle.toCircle_zsmul, map_zpow]
  rfl

private lemma density_character_nonzero {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    (i : Fin n) :
    ∃ m : ℕ, 0 < m ∧ ∀ (a : Fin d → ℤ) (s : Finset (Fin n)), s.Nonempty →
      ∑ j ∈ s, (((latticeMeasure (b j)).real Set.univ : ℂ)⁻¹) *
        (liftedLatticeCharacter (b i) (fun k => (m : ℤ) * a k) (z j) : ℂ) ≠ 0 := by
  classical
  let u (j : Fin n) (k : Fin d) : ℂˣ :=
    Units.mk0 (AddCircle.toCircle ((b i).equivFun (z j) k : UnitAddCircle) : ℂ)
      (Circle.coe_ne_zero _)
  let c (j : Fin n) : ℂ := (((latticeMeasure (b j)).real Set.univ : ℂ)⁻¹)
  have hc : ∀ s : Finset (Fin n), s.Nonempty → ∑ j ∈ s, c j ≠ 0 := by
    intro s hs
    have hp : 0 < ∑ j ∈ s, ((latticeMeasure (b j)).real Set.univ)⁻¹ :=
      Finset.sum_pos (fun j _ => inv_pos.mpr (latticeMeasure_mass_pos (b j))) hs
    have he : ∑ j ∈ s, c j = ((∑ j ∈ s, ((latticeMeasure (b j)).real Set.univ)⁻¹ : ℝ) : ℂ) := by
      simp only [c, Complex.ofReal_sum, Complex.ofReal_inv]
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  obtain ⟨m, hm, hm'⟩ := avoid_character_zeros u c hc
  refine ⟨m, hm, ?_⟩
  intro a s hs
  simpa only [lifted_character_product, u, c, Units.val_mk0] using hm' a s hs

private def refinedBasis {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (m : ℕ) (hm : 0 < m) : Basis (Fin d) ℝ (Fin d → ℝ) :=
  b.map (LinearEquiv.smulOfNeZero ℝ (Fin d → ℝ) (m : ℝ)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')))

private lemma refinedBasis_apply {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (m : ℕ) (hm : 0 < m) (k : Fin d) :
    refinedBasis b m hm k = (m : ℝ)⁻¹ • b k := rfl

private lemma refinedBasis_repr {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (m : ℕ) (hm : 0 < m) (x : Fin d → ℝ) (k : Fin d) :
    (refinedBasis b m hm).equivFun x k = (m : ℝ) * b.equivFun x k := by
  change (b.repr ((LinearEquiv.smulOfNeZero ℝ (Fin d → ℝ) (m : ℝ)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))).symm x)) k = _
  change (b.repr (((m : ℝ)⁻¹)⁻¹ • x)) k = _
  simp only [inv_inv, map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.equivFun_apply]

private lemma integerLattice_le_refined {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (m : ℕ) (hm : 0 < m) : integerLattice b ≤ integerLattice (refinedBasis b m hm) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have h := (integerLattice (refinedBasis b m hm)).smul_mem (m : ℤ)
    (Submodule.subset_span (Set.mem_range_self k))
  have he : (m : ℤ) • refinedBasis b m hm k = b k := by
    rw [refinedBasis_apply, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
  rwa [he] at h

private lemma lifted_refined_character {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (m : ℕ) (hm : 0 < m) (a : Fin d → ℤ) :
    liftedLatticeCharacter (refinedBasis b m hm) a =
      liftedLatticeCharacter b (fun k => (m : ℤ) * a k) := by
  apply AddChar.ext
  intro x
  apply Circle.ext
  rw [lifted_character_product, lifted_character_product]
  apply Finset.prod_congr rfl
  intro k _
  rw [refinedBasis_repr]
  have he : (((m : ℝ) * b.equivFun x k : ℝ) : UnitAddCircle) =
      (m : ℤ) • (b.equivFun x k : UnitAddCircle) := by
    rw [← AddCircle.coe_zsmul]
    simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [he, AddCircle.toCircle_zsmul, Circle.coe_zpow, ← zpow_mul]

private lemma lattice_character_trivial_on_lattice {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) (a : Fin d → ℤ) (l : integerLattice b) :
    liftedLatticeCharacter b a l = 1 := by
  change latticeCharacter b a (latticeProjection b l) = 1
  have h : latticeProjection b l = 0 := (QuotientAddGroup.eq_zero_iff _).mpr l.property
  rw [h, AddChar.map_zero_eq_one]

private lemma refined_fourier_vanishing {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f) (w : ℂ)
    (ht : ∀ᵐ x ∂volume, ∑ j, latticePeriodization (b j) f (latticeProjection (b j) (x - z j)) = w)
    (i : Fin n) :
    ∃ B : Basis (Fin d) ℝ (Fin d → ℝ), integerLattice (b i) ≤ integerLattice B ∧
      ∀ a : Fin d → ℤ, a ≠ 0 → characterIntegral f (liftedLatticeCharacter B a) = 0 := by
  classical
  obtain ⟨m, hmp, hm'⟩ := density_character_nonzero b z i
  refine ⟨refinedBasis (b i) m hmp, integerLattice_le_refined _ _ _, ?_⟩
  intro a ha
  let A : Fin d → ℤ := fun k => (m : ℤ) * a k
  have hA : A ≠ 0 := by
    intro h
    apply ha
    funext k
    exact (mul_eq_zero.mp (congrFun h k)).resolve_left (Int.natCast_ne_zero.mpr hmp.ne')
  let χ := liftedLatticeCharacter (b i) A
  obtain ⟨g, hg, hgc, hgi⟩ := character_test_function χ
    ((latticeCharacter_continuous (b i) A).comp (latticeProjection_continuous (b i)))
  have he := tiling_character_equation b z hf hm hg hgc w ht i A hA
  rw [hgi, mul_one] at he
  let s : Finset (Fin n) := Finset.univ.filter
    (fun j => ∀ l : integerLattice (b j), χ l = 1)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, lattice_character_trivial_on_lattice (b i) A⟩⟩
  have hn := hm' a s hs
  have he' : (∑ j ∈ s, (((latticeMeasure (b j)).real Set.univ : ℂ)⁻¹) * (χ (z j) : ℂ)) *
      characterIntegral f χ = 0 := by
    simpa only [s, χ, Finset.sum_filter, dite_eq_ite] using he
  have hz := (mul_eq_zero.mp he').resolve_left hn
  rw [lifted_refined_character]
  exact hz

private lemma lifted_character_zero {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    liftedLatticeCharacter b 0 = 1 := by
  apply AddChar.ext
  intro x
  apply Circle.ext
  simp only [lifted_character_product, Pi.zero_apply, zpow_zero, Finset.prod_const_one,
    one_apply, Circle.coe_one]

private lemma common_character_zero {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (i : Fin n) :
    commonCharacter b i 0 = 1 := by
  apply AddChar.ext
  intro q
  have he (x : Fin d → ℝ) : commonCharacter b i 0 (diagonalLift b x) = 1 := by
    change liftedLatticeCharacter (b i) 0 x = 1
    rw [lifted_character_zero, one_apply]
  exact congrFun ((diagonalLift_dense b).equalizer
    (commonCharacter_continuous b i 0) continuous_const (funext he)) q

private lemma periodization_weight_integral {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f) (w : ℂ)
    (ht : ∀ᵐ x ∂volume, ∑ j, latticePeriodization (b j) f (latticeProjection (b j) (x - z j)) = w)
    (i : Fin n) :
    (∑ j, (((latticeMeasure (b j)).real Set.univ : ℂ)⁻¹)) * (∫ x, f x) = w := by
  classical
  obtain ⟨g, hg, hgc, hgi⟩ := character_test_function
    (1 : AddChar (Fin d → ℝ) Circle) continuous_const
  have hgi' : (∫ x, g x) = 1 := by
    simpa only [characterIntegral, one_apply, Circle.coe_one, one_mul] using hgi
  have he (j : Fin n) := smoothed_component_coefficient b i j 0 hf hm hg hgc (z j)
  simp only [lifted_character_zero, common_character_zero, one_apply, Circle.coe_one,
    one_mul, mul_one, forall_const, dite_true, characterIntegral, hgi'] at he
  rw [Finset.sum_mul]
  simp_rw [← he]
  rw [← integral_finsetSum Finset.univ]
  · simp_rw [common_smoothing_sum b z hf hm hg hgc w ht, hgi', mul_one]
    simp
  · intro j _
    have hj := ((shiftedSmoothing (b j) f hf (periodizedContinuous (b j) g hg hgc) (z j)).continuous.comp
      (commonProjection_continuous b j)).continuousOn.integrableOn_compact
        (μ := compactHaar (commonCompactGroup b)) isCompact_univ
    simpa only [IntegrableOn, Measure.restrict_univ, Function.comp_def] using hj

private lemma lift_ae_from_fundamental {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    (P : (Fin d → ℝ) → Prop)
    (hP : ∀ x (l : integerLattice b), P (x + l) ↔ P x)
    (h : ∀ᵐ x ∂volume.restrict (ZSpan.fundamentalDomain b), P x) :
    ∀ᵐ x ∂volume, P x := by
  rw [ae_iff] at h ⊢
  apply (lattice_fundamental_op b).measure_zero_of_invariant
    {x | ¬P x}
  · intro l
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change (¬P (x + (-l).val.unop)) ↔ ¬P x
    exact not_congr (hP x ⟨(-l).val.unop, (-l).property⟩)
  · rwa [Measure.restrict_apply' (ZSpan.fundamentalDomain_measurableSet b)] at h

private lemma ae_summable_lattice {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f) :
    ∀ᵐ x ∂volume, Summable (fun l : integerLattice b => f (x + l)) := by
  apply lift_ae_from_fundamental b _
  · intro x l
    simpa only [Function.comp_def, Equiv.coe_addLeft, Submodule.coe_add, add_assoc] using
      (Equiv.addLeft l).summable_iff (f := fun k : integerLattice b => f (x + k))
  · apply (integrable_series (fun l : integerLattice b => fun x => f (x + l))
      (fun l => (hm.comp (measurable_id.add measurable_const)).aestronglyMeasurable) ?_).2
    have h := (lattice_fundamental_op b).lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)
    rw [← (integerLattice b).toAddSubgroup.equivOp.tsum_eq] at h
    exact h.symm ▸ hf.2.ne

private lemma latticeProjection_quasiMeasurePreserving {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    QuasiMeasurePreserving (latticeProjection b) volume (latticeMeasure b) where
  aemeasurable := (latticeProjection_continuous b).measurable.aemeasurable
  absolutelyContinuous := (lattice_fundamental_op b).absolutelyContinuous_map

private lemma fourier_vanishing_gives_tiling {d : ℕ}
    (b : Basis (Fin d) ℝ (Fin d → ℝ)) {f : (Fin d → ℝ) → ℂ}
    (hf : Integrable f) (hm : Measurable f)
    (hv : ∀ a : Fin d → ℤ, a ≠ 0 → characterIntegral f (liftedLatticeCharacter b a) = 0) :
    ∃ c : ℂ, c = (∫ x, f x) / ((latticeMeasure b).real Set.univ : ℂ) ∧
      ∀ᵐ x ∂volume, HasSum (fun l : integerLattice b => f (x - l)) c := by
  let c : ℂ := (∫ x, f x) / ((latticeMeasure b).real Set.univ : ℂ)
  have hF := integrable_lattice_periodization b hf hm
  have he : (fun q => latticePeriodization b f q - c) =ᵐ[latticeMeasure b] 0 := by
    apply lattice_coefficients_unique b (hF.sub (integrable_const c))
    intro a
    have hχc := latticeCharacter_continuous b a
    have hi : Integrable (fun q => latticeMonomial b a q * latticePeriodization b f q)
        (latticeMeasure b) := by
      simp_rw [latticeMonomial_apply]
      exact circle_character_integrable_mul hF _ hχc.measurable
    have hj : Integrable (fun q => latticeMonomial b a q * c) (latticeMeasure b) := by
      simpa only [Measure.restrict_univ] using
        ((latticeMonomial b a).continuous.continuousOn.integrableOn_compact
          (μ := latticeMeasure b) isCompact_univ).mul_const c
    change (∫ x, latticeMonomial b a x * (latticePeriodization b f x - c) ∂latticeMeasure b) = 0
    simp_rw [mul_sub]
    rw [integral_sub hi hj]
    by_cases ha : a = 0
    · subst a
      simp only [latticeMonomial_zero, ContinuousMap.one_apply, one_mul, integral_const,
        ← unfold_lattice_integral b hf hm, c, sub_eq_zero]
      change (∫ x, f x) = ((latticeMeasure b).real Set.univ : ℂ) *
        ((∫ x, f x) / ((latticeMeasure b).real Set.univ : ℂ))
      field_simp [Complex.ofReal_ne_zero.mpr (latticeMeasure_mass_pos b).ne']
    · simp_rw [latticeMonomial_apply]
      rw [character_periodization_integral b _ hχc hf hm]
      have hv' : characterIntegral f ((latticeCharacter b a).compAddMonoidHom
          (latticeProjection b)) = 0 := hv a ha
      rw [hv', integral_mul_const]
      obtain ⟨x, hx⟩ := lifted_character_nontrivial b ha
      have hx' : latticeCharacter b a (latticeProjection b x) ≠ 1 := hx
      rw [integral_character_zero (latticeMeasure b) _ hx', zero_mul, sub_self]
  have hq : latticePeriodization b f =ᵐ[latticeMeasure b] (fun _ => c) := by
    filter_upwards [he] with q hq
    exact sub_eq_zero.mp hq
  have hx := (latticeProjection_quasiMeasurePreserving b).ae_eq_comp hq
  refine ⟨c, rfl, ?_⟩
  filter_upwards [hx, ae_summable_lattice b hf hm] with x hx hs
  change latticePeriodization b f (latticeProjection b x) = c at hx
  rw [lattice_periodization_apply] at hx
  have hsum : HasSum (fun l : integerLattice b => f (x + l)) c := hx ▸ hs.hasSum
  simpa only [Function.comp_def, Equiv.neg_apply, Submodule.coe_neg, sub_eq_add_neg] using
    ((Equiv.neg (integerLattice b)).hasSum_iff.mpr hsum)

private lemma family_periodization_eq {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f) (w : ℂ)
    (ht : ∀ᵐ x ∂volume, HasSum
      (fun p : (j : Fin n) × integerLattice (b j) => f (x - (p.2 + z p.1))) w) :
    ∀ᵐ x ∂volume, ∑ j, latticePeriodization (b j) f (latticeProjection (b j) (x - z j)) = w := by
  have hs (j : Fin n) : ∀ᵐ x ∂volume,
      Summable (fun l : integerLattice (b j) => f (x - (l + z j))) := by
    have hh := (measurePreserving_sub_right volume (z j)).quasiMeasurePreserving.ae
      (ae_summable_lattice (b j) hf hm)
    filter_upwards [hh] with x hx
    have he := (Equiv.neg (integerLattice (b j))).summable_iff.mpr hx
    convert he using 1
    funext l
    congr 1
    simp only [Equiv.neg_apply, Submodule.coe_neg]
    abel
  have hp : ∀ᵐ x ∂volume,
      ∑ j, latticePeriodization (b j) f (latticeProjection (b j) (x - z j)) = w := by
    filter_upwards [ht, ae_all_iff.mpr hs] with x hx hsx
    have he (j : Fin n) :
        HasSum (fun l : integerLattice (b j) => f (x - (l + z j)))
          (latticePeriodization (b j) f (latticeProjection (b j) (x - z j))) := by
      rw [lattice_periodization_apply]
      have hh := (Equiv.neg (integerLattice (b j))).tsum_eq
        (fun l : integerLattice (b j) => f (x - z j + l))
      have he' : ∑' l : integerLattice (b j), f (x - (l + z j)) =
          ∑' l : integerLattice (b j), f (x - z j + l) := by
        convert hh using 1
        congr 1
        funext l
        congr 1
        simp only [Equiv.neg_apply, Submodule.coe_neg]
        abel
      exact he' ▸ (hsx j).hasSum
    exact (hx.sigma he).unique (hasSum_fintype _ ) |>.symm
  exact hp

private lemma measurable_family_tiling {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) (hm : Measurable f) (w : ℂ)
    (ht : ∀ᵐ x ∂volume, HasSum
      (fun p : (j : Fin n) × integerLattice (b j) => f (x - (p.2 + z p.1))) w) :
    ∀ i : Fin n, ∃ B : Basis (Fin d) ℝ (Fin d → ℝ),
      integerLattice (b i) ≤ integerLattice B ∧
        ∃ c : ℂ, c = (∫ x, f x) / ((latticeMeasure B).real Set.univ : ℂ) ∧
          ∀ᵐ x ∂volume, HasSum (fun l : integerLattice B => f (x - l)) c := by
  have hp := family_periodization_eq b z hf hm w ht
  intro i
  obtain ⟨B, hB, hv⟩ := refined_fourier_vanishing b z hf hm w hp i
  exact ⟨B, hB, fourier_vanishing_gives_tiling B hf hm hv⟩

private lemma family_tiling {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) (w : ℂ)
    (ht : ∀ᵐ x ∂volume, HasSum
      (fun p : (j : Fin n) × integerLattice (b j) => f (x - (p.2 + z p.1))) w) :
    ∀ i : Fin n, ∃ B : Basis (Fin d) ℝ (Fin d → ℝ),
      integerLattice (b i) ≤ integerLattice B ∧
        ∃ c : ℂ, c = (∫ x, f x) / ((latticeMeasure B).real Set.univ : ℂ) ∧
          ∀ᵐ x ∂volume, HasSum (fun l : integerLattice B => f (x - l)) c := by
  let f' := hf.1.mk f
  have hff' : f =ᵐ[volume] f' := hf.1.ae_eq_mk
  have hm : Measurable f' := hf.1.measurable_mk
  have hf' : Integrable f' := hf.congr hff'
  have hfamily : ∀ᵐ x ∂volume, HasSum
      (fun p : (j : Fin n) × integerLattice (b j) => f' (x - (p.2 + z p.1))) w := by
    have he (p : (j : Fin n) × integerLattice (b j)) :
        ∀ᵐ x ∂volume, f (x - (p.2 + z p.1)) = f' (x - (p.2 + z p.1)) :=
      (measurePreserving_sub_right volume (p.2 + z p.1)).quasiMeasurePreserving.ae_eq_comp hff'
    filter_upwards [ht, ae_all_iff.mpr he] with x hx he
    exact hx.congr_fun (fun p => (he p).symm)
  intro i
  obtain ⟨B, hB, c, hmean, hc⟩ := measurable_family_tiling b z hf' hm w hfamily i
  refine ⟨B, hB, c, ?_, ?_⟩
  · rw [hmean, integral_congr_ae hff']
  have he (l : integerLattice B) : ∀ᵐ x ∂volume, f (x - l) = f' (x - l) :=
    (measurePreserving_sub_right volume (l : Fin d → ℝ)).quasiMeasurePreserving.ae_eq_comp hff'
  filter_upwards [hc, ae_all_iff.mpr he] with x hx he
  exact hx.congr_fun he

private lemma family_weight_integral_real {d n : ℕ}
    (b : Fin n → Basis (Fin d) ℝ (Fin d → ℝ)) (z : Fin n → (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f) (w : ℝ)
    (ht : ∀ᵐ x ∂volume, HasSum
      (fun p : (j : Fin n) × integerLattice (b j) => f (x - (p.2 + z p.1))) (w : ℂ))
    (i : Fin n) : (∫ x, f x).im = 0 := by
  classical
  let f' := hf.1.mk f
  have hff' : f =ᵐ[volume] f' := hf.1.ae_eq_mk
  have hm : Measurable f' := hf.1.measurable_mk
  have hf' : Integrable f' := hf.congr hff'
  have ht' : ∀ᵐ x ∂volume, HasSum
      (fun p : (j : Fin n) × integerLattice (b j) => f' (x - (p.2 + z p.1))) (w : ℂ) := by
    have he (p : (j : Fin n) × integerLattice (b j)) :
        ∀ᵐ x ∂volume, f (x - (p.2 + z p.1)) = f' (x - (p.2 + z p.1)) :=
      (measurePreserving_sub_right volume (p.2 + z p.1)).quasiMeasurePreserving.ae_eq_comp hff'
    filter_upwards [ht, ae_all_iff.mpr he] with x hx he
    exact hx.congr_fun (fun p => (he p).symm)
  have he := periodization_weight_integral b z hf' hm (w : ℂ)
    (family_periodization_eq b z hf' hm (w : ℂ) ht') i
  have he' : ((∑ j, ((latticeMeasure (b j)).real Set.univ)⁻¹ : ℝ) : ℂ) * (∫ x, f' x) = w := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_inv] using he
  have hp : 0 < ∑ j, ((latticeMeasure (b j)).real Set.univ)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.mpr (latticeMeasure_mass_pos (b j)))
      ⟨i, Finset.mem_univ i⟩
  have him := congrArg Complex.im he'
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  rw [integral_congr_ae hff']
  exact (mul_eq_zero.mp him).resolve_left hp.ne'

namespace IsWeightedTiling

/-- Suppose the translates of an integrable function on `Fin d → ℝ` by a finite family of
translated, discrete, full-rank integer lattices sum almost everywhere for product Lebesgue
measure to a real constant.
For each component lattice there is a discrete, full-rank integer lattice containing it
whose untranslated occurrences give a weighted tiling of the same function. The output
weight may differ from the input weight. Overlapping translates contribute with multiplicity. -/
public theorem exists_containing_lattice_tiling {d n : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : Integrable f volume)
    (L : Fin n → Submodule ℤ (Fin d → ℝ))
    (hL : ∀ j, ∃ hd : DiscreteTopology (L j), letI := hd; IsZLattice ℝ (L j))
    (z : Fin n → Fin d → ℝ)
    (hTile : IsWeightedTiling f (fun p : (j : Fin n) × L j => (p.2 : Fin d → ℝ) + z p.1)) :
    ∀ j : Fin n, ∃ L' : Submodule ℤ (Fin d → ℝ),
      ∃ hd : DiscreteTopology L', letI := hd
      IsZLattice ℝ L' ∧ L j ≤ L' ∧ IsWeightedTiling f (fun l : L' => (l : Fin d → ℝ)) := by
  classical
  have hbasis (j : Fin n) :
      ∃ b : Basis (Fin d) ℝ (Fin d → ℝ), integerLattice b = L j := by
    obtain ⟨hd, hspan⟩ := hL j
    let := hd
    let : IsZLattice ℝ (L j) := hspan
    exact ⟨_, (IsZLattice.basis (L j)).ofZLatticeBasis_span ℝ⟩
  choose b hb using hbasis
  let e : ((j : Fin n) × integerLattice (b j)) ≃ ((j : Fin n) × L j) :=
    Equiv.sigmaCongrRight (fun j =>
      { toFun := fun x => ⟨x.val, hb j ▸ x.property⟩
        invFun := fun x => ⟨x.val, (hb j).symm ▸ x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  let v : ((j : Fin n) × L j) → Fin d → ℝ := fun p => (p.2 : Fin d → ℝ) + z p.1
  have ht' : IsWeightedTiling f
      (fun p : (j : Fin n) × integerLattice (b j) => (p.2 : Fin d → ℝ) + z p.1) := by
    change IsWeightedTiling f (v ∘ e)
    exact (comp_equiv_iff e).mpr (show IsWeightedTiling f v from hTile)
  obtain ⟨w, ht⟩ := ht'
  intro j
  obtain ⟨B, hB, c, hmean, hc⟩ := family_tiling b z hf (w : ℂ) ht j
  refine ⟨integerLattice B, inferInstance, ⟨ZSpan.span_top B⟩, ?_, c.re, ?_⟩
  · rw [← hb j]
    exact hB
  · have hm : c.im = 0 := by
      rw [hmean]
      have hi := family_weight_integral_real b z hf w ht j
      simp [Complex.div_im, hi]
    have he : (c.re : ℂ) = c := by
      apply Complex.ext <;> simp [hm]
    rw [he]
    exact hc

end IsWeightedTiling

end

end MeasureTheory
