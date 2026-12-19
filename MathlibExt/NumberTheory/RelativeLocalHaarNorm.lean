/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

/-!
# Relative field norm and the additive Haar modulus

Scaling every coordinate of a finite-dimensional vector space multiplies the base-field
Haar factor once per coordinate. Equal-norm scalars have the same Haar factor, since they
send the unit ball to the same ball. Apply these facts to the field norm.
-/

namespace MathlibExt.NumberTheory
open MeasureTheory MeasureTheory.Measure Metric Set Module Algebra
open IntermediateField
open scoped Function IntermediateField NNReal ENNReal Pointwise Topology

private theorem sameNormHaar {F : Type*} [NontriviallyNormedField F] [ProperSpace F]
    (u v : Fˣ) (h : ‖(u : F)‖ = ‖(v : F)‖) : distribHaarChar F u = distribHaarChar F v := by
  let measurableF : MeasurableSpace F := borel F
  have borelF : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  let B := closedBall (0:F) 1
  have h₀ : μ B ≠ 0 := (measure_closedBall_pos μ _ one_pos).ne'
  have hfin : μ B ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  apply ENNReal.coe_injective
  rw [distribHaarChar_eq_div h₀ hfin,distribHaarChar_eq_div h₀ hfin]
  change μ ((u:F) • closedBall (0:F) 1)/_ = μ ((v:F) • closedBall (0:F) 1)/_
  rw [smul_closedBall' u.ne_zero,smul_closedBall' v.ne_zero,h]; simp

private theorem scalarHaar {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [CompleteSpace K] [ProperSpace K] [ProperSpace L] [NormedAlgebra K L] [FiniteDimensional K L]
    (t : Kˣ) : distribHaarChar L (Units.map (algebraMap K L).toMonoidHom t) =
      distribHaarChar K t ^ finrank K L := by
  classical
  let measurableK : MeasurableSpace K := borel K
  let measurableL : MeasurableSpace L := borel L
  have borelK : BorelSpace K := ⟨rfl⟩
  have borelL : BorelSpace L := ⟨rfl⟩
  let ι := Fin (finrank K L)
  let b := Module.finBasis K L
  let e : (ι → K) ≃ₗ[K] L := b.equivFun.symm
  let μ : Measure K := Measure.addHaar
  let ν : Measure (ι → K) := Measure.pi fun _ ↦ μ
  let ρ : Measure L := ν.map e
  let B := closedBall (0:K) 1
  let S := Set.pi Set.univ (fun _ : ι ↦ B)
  have me : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have box (s : Set (ι → K)) : ρ (e '' s) = ν s := by
    change ν.map e (e '' s) = ν s
    rw [me.map_apply, Set.preimage_image_eq _ e.injective]
  have b₀ : μ B ≠ 0 := (measure_closedBall_pos μ _ one_pos).ne'
  have bfin : μ B ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have mass : ρ (e '' S) = μ B ^ finrank K L := by rw [box]; simp [ν,S,Measure.pi_pi,ι]
  have zero : ρ (e '' S) ≠ 0 := mass ▸ pow_ne_zero _ b₀
  have fin : ρ (e '' S) ≠ ⊤ := mass ▸ ENNReal.pow_ne_top bfin
  let tL := Units.map (algebraMap K L).toMonoidHom t
  have image : tL • (e '' S) = e '' (t • S) := by
    have commute (a : ι → K) : e (t • a) = tL • e a := by
      change e ((t:K) • a) = algebraMap K L (t:K) * e a
      rw [e.map_smul,Algebra.smul_def]
    ext x; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨t • a,⟨a,ha,rfl⟩,commute a⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨e a,⟨a,ha,rfl⟩,(commute a).symm⟩
  apply distribHaarChar_eq_of_measure_smul_eq_mul zero fin
  rw [image,box,mass]; simp only [S,smul_set_pi,ν,Measure.pi_pi,Pi.smul_apply]
  change (∏ _ : ι, μ (t • B)) = _
  simp [ι,← distribHaarChar_mul μ,mul_pow]

private theorem normSize {K L : Type*} [NontriviallyNormedField K] [NormedField L]
    [CompleteSpace K] [IsUltrametricDist K] [NormedAlgebra K L] [FiniteDimensional K L] (x : L) :
    ‖Algebra.norm K x‖ = ‖x‖ ^ finrank K L := by
  let E := K⟮x⟯
  let B := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) x)
  have h := B.norm_gen_eq_coeff_zero_minpoly
  have mn := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) x)
  have h0 := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K L x
  rw [← NormedAlgebra.norm_eq_spectralNorm] at h0
  have c : ‖(minpoly K x).coeff 0‖ = ‖x‖ ^ (minpoly K x).natDegree := by
    rw [h0,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _),one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr mn.ne'),Real.rpow_one]
  rw [Algebra.norm_eq_norm_adjoin, norm_pow]
  change ‖Algebra.norm K B.gen‖ ^ finrank E L = _
  rw [h,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have m : minpoly K B.gen = minpoly K x := IntermediateField.minpoly_gen K x
  have d : (minpoly K x).natDegree = finrank K E := by
    rw [← m, B.natDegree_minpoly,← B.finrank]
  rw [m,c,← pow_mul,d,Module.finrank_mul_finrank]

/-- **The additive Haar modulus upstairs equals the modulus of the field norm downstairs.**
For a nonzero scalar in a finite extension of nonarchimedean local fields, the normalized
factor for the image of an additive measurable set is exactly the base factor of the norm.
There is no degree root in this Haar normalization.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 13,
Lemma 13.19, p. 7, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes13.pdf>. -/
public theorem local_haar_modulus_of_multiplication_eq_modulus_of_norm
    (K L : Type*) [NontriviallyNormedField K] [NontriviallyNormedField L] [CompleteSpace K]
    [IsUltrametricDist K] [ProperSpace K] [ProperSpace L] [NormedAlgebra K L]
    [FiniteDimensional K L] (x : Lˣ) :
    distribHaarChar L x = distribHaarChar K (Units.map (Algebra.norm K) x) := by
  let t := Units.map (Algebra.norm K) x
  have h := sameNormHaar (x ^ finrank K L) (Units.map (algebraMap K L).toMonoidHom t) (by
    simpa [t,norm_pow] using (normSize (K := K) (x : L)).symm)
  rw [map_pow,scalarHaar] at h
  exact (pow_left_inj₀ (by positivity) (by positivity) (Module.finrank_pos.ne')).mp h

/-- **A uniformizer scales additive Haar measure by the inverse residue cardinality.**
The compact open integer ring is partitioned by its residue classes, each a translate
of the image of the ring under multiplication by the uniformizer.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 13,
Proposition 13.16 and proof of Lemma 13.19, pp. 5–7,
<https://math.mit.edu/classes/18.785/2021fa/LectureNotes13.pdf>. -/
public theorem local_uniformizer_haar_modulus_eq_inverse_residue_card
    {F : Type*} [NontriviallyNormedField F] [ProperSpace F]
    (O : Subring F) [IsLocalRing O] (ho : IsOpen (O : Set F)) (hc : IsCompact (O : Set F))
    [Finite (IsLocalRing.ResidueField O)] (π : O) (hπ : (π : F) ≠ 0)
    (hgen : IsLocalRing.maximalIdeal O = Ideal.span {π}) :
    distribHaarChar F (Units.mk0 (π : F) hπ) = (Nat.card (IsLocalRing.ResidueField O) : ℝ≥0)⁻¹ := by
  classical
  let measurableF : MeasurableSpace F := borel F
  have borelF : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  let κ := IsLocalRing.ResidueField O
  let finiteκ : Fintype κ := Fintype.ofFinite κ
  let r := IsLocalRing.residue O
  let s := fun a : κ ↦ (IsLocalRing.residue_surjective (R := O) a).choose
  have rs (a : κ) : r (s a) = a := (IsLocalRing.residue_surjective (R := O) a).choose_spec
  let A : Set F := (π : F) • (O:Set F)
  let U := fun a : κ ↦ (s a : F) +ᵥ A
  have mem (a : κ) (x : F) : x ∈ U a ↔ ∃ z : O, (z:F)=x ∧ r z = a := by
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,h⟩
      let b : O := ⟨u,hu⟩
      refine ⟨s a + π*b,h,?_⟩
      have hz : r π = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr (hgen ▸ Ideal.subset_span rfl)
      simp [map_add,map_mul,hz,rs]
    · rintro ⟨z,rfl,hz⟩
      have H : z-s a ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.residue_eq_zero_iff _).mp (by
        rw [map_sub,hz,rs,sub_self])
      rw [hgen,Ideal.mem_span_singleton] at H
      obtain ⟨b,hb⟩ := H
      refine ⟨(π : F)*(b:F),⟨(b:F),b.property,rfl⟩,?_⟩
      exact congrArg Subtype.val (show s a + π*b = z by rw [← hb]; abel)
  have un : ⋃ a, U a = (O:Set F) := by
    ext x; simp only [Set.mem_iUnion,mem]; constructor
    · rintro ⟨_,b,rfl,_⟩; exact b.property
    · intro hx; exact ⟨r ⟨x,hx⟩,⟨x,hx⟩,rfl,rfl⟩
  have disj : Pairwise (Disjoint on U) := by
    intro a b hab; apply Set.disjoint_left.mpr; intro x hx hy
    obtain ⟨z,rfl,hz⟩ := (mem a x).mp hx
    obtain ⟨y,hy,hr⟩ := (mem b _).mp hy
    exact hab (hz.symm.trans ((congrArg r (Subtype.ext hy)).symm.trans hr))
  have mass : μ (O:Set F) = (Nat.card κ : ℝ≥0∞) * μ A := by
    conv_lhs => rw [← un]
    rw [measure_iUnion disj (fun a ↦ (ho.smul₀ hπ).measurableSet.const_vadd _)]
    simp [U,measure_vadd,tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]
  apply distribHaarChar_eq_of_measure_smul_eq_mul (ho.measure_ne_zero μ ⟨0,O.zero_mem⟩)
    (hc.measure_ne_top) (s := (O:Set F))
  have nz : Nat.card κ ≠ 0 := Nat.card_pos.ne'
  change μ A = _
  rw [mass,ENNReal.coe_inv (Nat.cast_ne_zero.mpr nz),ENNReal.coe_natCast,← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr nz) (ENNReal.natCast_ne_top _),one_mul]

end MathlibExt.NumberTheory
