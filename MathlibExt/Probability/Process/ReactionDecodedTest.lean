/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionLocalDecoder
public import MathlibExt.Probability.Process.RealObservationLimit

/-! # Testing a local path pair from its jointly distributed input data -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal Topology

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory ReactionGrid

-- Evaluate the local path at a time using the cell containing that time.
noncomputable def decodeLocalEval {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) {s : ℕ → ℝ≥0} (hs : IsPartition s) (t : ℝ≥0)
    (data : LocalDriverData d R) : Fin d → ℝ :=
  integerVector d (decodeLocalInCell r ζ s (hs.exists_mem_cell t).choose t data)

lemma measurable_decodeLocalEval {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) {s : ℕ → ℝ≥0} (hs : IsPartition s) (t : ℝ≥0) :
    Measurable (decodeLocalEval r ζ hs t) :=
  (measurable_of_countable (integerVector d)).comp (measurable_decodeLocalInCell _ _ _ _ _)

lemma decodeLocalEval_eq_inCell {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) {s : ℕ → ℝ≥0} (hs : IsPartition s) (data : LocalDriverData d R)
    (hm : ∀ m i, Monotone (data.2 m i)) (hR : ∀ m i, IsRightContinuous (data.2 m i))
    (hzero : ∀ m i, data.2 m i 0 = 0) {m : ℕ} {t : ℝ≥0} (ht : t ∈ Icc (s m) (s (m + 1))) :
    decodeLocalEval r ζ hs t data = integerVector d (decodeLocalInCell r ζ s m t data) := by
  let l := (hs.exists_mem_cell t).choose
  have hl : t ∈ Icc (s l) (s (l + 1)) := (hs.exists_mem_cell t).choose_spec
  have hs0 (m : ℕ) : decodeLocalInCell r ζ s m (s m) data = decodeLocalEndpoint r ζ s data m := by
    unfold decodeLocalInCell
    rw [tsub_self]
    exact decodeReactionState_zero (data.2 m) r ζ _ (hm m) (hR m) (hzero m)
  have adj (u v : ℕ) (huv : u < v)
      (hu : t ∈ Icc (s u) (s (u + 1))) (hv : t ∈ Icc (s v) (s (v + 1))) :
      decodeLocalInCell r ζ s u t data = decodeLocalInCell r ζ s v t data := by
    have hvu : v ≤ u + 1 := hs.2.1.le_iff_le.mp (hv.1.trans hu.2)
    have he : v = u + 1 := le_antisymm hvu (Nat.succ_le_of_lt huv)
    subst v
    have ht' : t = s (u + 1) := le_antisymm hu.2 hv.1
    rw [ht', hs0]
    rfl
  unfold decodeLocalEval
  change integerVector d (decodeLocalInCell r ζ s l t data) = _
  apply congrArg (integerVector d)
  rcases lt_trichotomy l m with h | h | h
  · exact adj l m h hl ht
  · rw [h]
  · exact (adj m l h ht hl).symm

-- The càdlàg path reconstructed from the local data's evaluations on the finite grid.
noncomputable def decodedLocalGrid {d R : ℕ} (r : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) {s : ℕ → ℝ≥0} (hs : IsPartition s) (n : ℕ)
    (data : LocalDriverData d R) : ReactionPath d :=
  fromSamples n (fun j ↦ decodeLocalEval r ζ hs (grid n j.val) data)

lemma measurable_decodedLocalGridTest {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) {s : ℕ → ℝ≥0} (hs : IsPartition s) (n : ℕ)
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) :
    Measurable (fun data ↦ f (decodedLocalGrid r ζ hs n data,
      decodedLocalGrid r' ζ hs n data)) := by
  let A (data : LocalDriverData d R) (j : Fin (cap n + 1)) :=
    decodeLocalEval r ζ hs (grid n j.val) data
  let B (data : LocalDriverData d R) (j : Fin (cap n + 1)) :=
    decodeLocalEval r' ζ hs (grid n j.val) data
  have hA : Measurable A := Measurable.of_eval fun j ↦ measurable_decodeLocalEval r ζ hs _
  have hB : Measurable B := Measurable.of_eval fun j ↦ measurable_decodeLocalEval r' ζ hs _
  exact (hf.comp ((continuous_fromSamples (d := d) n).prodMap (continuous_fromSamples n)))
    |>.measurable.comp (hA.prodMk hB)

-- The limit of the grid tests when it exists, and zero on inputs where it does not.
noncomputable def decodedLocalTest {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) {s : ℕ → ℝ≥0} (hs : IsPartition s)
    (f : ReactionPath d × ReactionPath d → ℝ) : LocalDriverData d R → ℝ :=
  realObservationLimit fun n data ↦
    f (decodedLocalGrid r ζ hs n data, decodedLocalGrid r' ζ hs n data)

lemma measurable_decodedLocalTest {d R : ℕ} (r r' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (ζ : Fin R → Fin d → ℤ) {s : ℕ → ℝ≥0} (hs : IsPartition s)
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) :
    Measurable (decodedLocalTest r r' ζ hs f) :=
  measurable_realObservationLimit fun n ↦ measurable_decodedLocalGridTest r r' ζ hs n hf

end ProbabilityTheory.ReactionTimeChange

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange

open ProbabilityTheory ReactionGrid

-- Local path tests recovered on the original input law. On the given local coupling, the decoded
-- grid tests converge to the actual whole-path pair test, almost surely.
--
-- Source: derived here from input decoding and product-J1 convergence of lattice grid paths.
theorem IsLocalCRPCoupling.ae_tendsto_decodedLocalGridTest {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {d R : ℕ} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {s : ℕ → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin R × ℕ → ℝ≥0 → Ω → ℕ} (h : IsLocalCRPCoupling d R P I ζ r r' s X Z N)
    (hs : IsPartition s) {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) :
    ∀ᵐ ω ∂P,
      let data : LocalDriverData d R := (I ω, fun m k t ↦ N (k, m) t ω)
      Tendsto (fun n ↦ f (decodedLocalGrid r ζ hs n data, decodedLocalGrid r' ζ hs n data))
        atTop (𝓝 (f (X ω, Z ω))) := by
  filter_upwards [h.ae_decodeInCell hs, h.ae_lattice_values hs] with ω hdec hlat
  intro data
  have he (t : ℝ≥0) : decodeLocalEval r ζ hs t data = X ω t ∧
      decodeLocalEval r' ζ hs t data = Z ω t :=
    hdec (hs.exists_mem_cell t).choose t (hs.exists_mem_cell t).choose_spec
  have hX (n : ℕ) : decodedLocalGrid r ζ hs n data = approximation n (X ω) := by
    have he' : (fun j : Fin (cap n + 1) ↦ decodeLocalEval r ζ hs (grid n j.val) data) =
        fun j ↦ X ω (grid n j.val) := funext fun j ↦ (he _).1
    exact congrArg (fromSamples n) he'
  have hZ (n : ℕ) : decodedLocalGrid r' ζ hs n data = approximation n (Z ω) := by
    have he' : (fun j : Fin (cap n + 1) ↦ decodeLocalEval r' ζ hs (grid n j.val) data) =
        fun j ↦ Z ω (grid n j.val) := funext fun j ↦ (he _).2
    exact congrArg (fromSamples n) he'
  simp only [hX, hZ]
  exact (hf.tendsto (X ω, Z ω)).comp (tendsto_pair_of_j1
    (j1Converges_grid_approximation (X ω) hlat.1) (j1Converges_grid_approximation (Z ω) hlat.2))

-- Transferring a whole-path test by the local input law. On any other probability space with that
-- same input law, the measurable decoded test has the same integral as the original local path
-- test. This does not require a measurability assumption on the whole path product.
--
-- Source: derived here by transporting the measurable scalar limit of the finite grid tests.
theorem IsLocalCRPCoupling.integral_decodedLocalTest_of_same_input {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {d R : ℕ} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {s : ℕ → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin R × ℕ → ℝ≥0 → Ω → ℕ} (h : IsLocalCRPCoupling d R P I ζ r r' s X Z N)
    (hs : IsPartition s) {data : Ω' → LocalDriverData d R}
    (hl : IdentDistrib (fun ω ↦ (I ω, fun m k t ↦ N (k, m) t ω)) data P Q)
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) :
    (∫ ω, f (X ω, Z ω) ∂P) = ∫ ω', decodedLocalTest r r' ζ hs f (data ω') ∂Q := by
  have hEq : (fun ω ↦ f (X ω, Z ω)) =ᵐ[P]
      fun ω ↦ decodedLocalTest r r' ζ hs f (I ω, fun m k t ↦ N (k, m) t ω) := by
    filter_upwards [h.ae_tendsto_decodedLocalGridTest hs hf] with ω hω
    exact (realObservationLimit_eq_of_tendsto hω).symm
  exact (integral_congr_ae hEq).trans
    ((hl.comp (measurable_decodedLocalTest r r' ζ hs hf)).integral_eq)

-- Grid tests also converge after transferring the input law.
--
-- Source: derived here by transporting the measurable Cauchy event of the decoded observations.
theorem IsLocalCRPCoupling.ae_tendsto_decodedLocalGridTest_of_same_input {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {d R : ℕ} {I : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {r r' : Fin R → (Fin d → ℝ) → ℝ≥0} {s : ℕ → ℝ≥0} {X Z : Ω → ReactionPath d}
    {N : Fin R × ℕ → ℝ≥0 → Ω → ℕ} (h : IsLocalCRPCoupling d R P I ζ r r' s X Z N)
    (hs : IsPartition s) {data : Ω' → LocalDriverData d R} {ν : Measure (LocalDriverData d R)}
    (hl : HasLaw (fun ω ↦ (I ω, fun m k t ↦ N (k, m) t ω)) ν P) (hdata : HasLaw data ν Q)
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) :
    ∀ᵐ ω' ∂Q, Tendsto (fun n ↦ f (decodedLocalGrid r ζ hs n (data ω'),
      decodedLocalGrid r' ζ hs n (data ω'))) atTop
      (𝓝 (decodedLocalTest r r' ζ hs f (data ω'))) := by
  let g (n : ℕ) (p : LocalDriverData d R) :=
    f (decodedLocalGrid r ζ hs n p, decodedLocalGrid r' ζ hs n p)
  let bad := {p | ¬ CauchySeq (fun n ↦ g n p)}
  have hbad : MeasurableSet bad := (measurableSet_realObservationCauchy
    (fun n ↦ measurable_decodedLocalGridTest r r' ζ hs n hf)).compl
  have hzero : P {ω | (I ω, fun m k t ↦ N (k, m) t ω) ∈ bad} = 0 := by
    apply ae_iff.mp
    filter_upwards [h.ae_tendsto_decodedLocalGridTest hs hf] with ω hω
    exact hω.cauchySeq
  have hz : Q {ω | data ω ∈ bad} = 0 := by
    calc
      _ = ν bad := hdata.measure_eq (p := (· ∈ bad)) hbad
      _ = P {ω | (I ω, fun m k t ↦ N (k, m) t ω) ∈ bad} :=
        (hl.measure_eq (p := (· ∈ bad)) hbad).symm
      _ = 0 := hzero
  filter_upwards [ae_iff.mpr hz] with ω hw
  exact tendsto_realObservationLimit_of_cauchy hw

end WantedExt.Biology.LocalCommonReactionPathWanted
