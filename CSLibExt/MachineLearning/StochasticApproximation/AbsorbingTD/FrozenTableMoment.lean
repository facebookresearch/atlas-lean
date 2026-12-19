/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.FreshEpisode

/-!
# Frozen-table path increment: measurability, pointwise bound, and `L^2` moment

For one fresh completed episode, the full-episode increment at a fixed
coordinate is jointly measurable in the frozen table and episode, and its absolute value is
at most twice the frozen table sup norm times the episode length plus the absolute value of
the terminal return, and it is square-integrable when the past table, length and return are.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning.StochasticApproximation.AbsorbingTD

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*)

/-- Joint measurability of the frozen-table increment in `(v, e)` at fixed `i`.

For a fixed coordinate, the increment is a finite sum of marked edge
differences plus one marked terminal difference, each depending measurably
on the table and the real outcome once the countable skeleton is fixed. -/
theorem measurable_joint_frozen_increment [Countable S] [Countable T]
    (i : S) :
    Measurable (fun p : (S → ℝ) × Episode S T =>
      pathIncrement S T p.1 p.2 i) := by
  classical
  have hCount : Countable (Skel S T) := by unfold Skel; infer_instance
  have hSing : MeasurableSingletonClass (Skel S T) := ⟨fun _ => trivial⟩
  have hsec : ∀ (j : S) (sk : Skel S T),
      Measurable (fun p : (S → ℝ) × ℝ =>
        pathIncrement S T p.1 (sk, p.2) j) := by
    intro j sk
    obtain ⟨k, s, t⟩ := sk
    have hcoord : ∀ b : S,
        Measurable (fun p : (S → ℝ) × ℝ => p.1 b) :=
      fun b => (measurable_pi_apply b).comp measurable_fst
    have hret : Measurable (fun p : (S → ℝ) × ℝ => p.2) := measurable_snd
    have hterm : ∀ ℓ : Fin k, Measurable (fun p : (S → ℝ) × ℝ =>
        (if s ℓ.castSucc = j then p.1 (s ℓ.succ) - p.1 j else 0)) := by
      intro ℓ
      by_cases hc : s ℓ.castSucc = j
      · simp only [hc, ite_true]
        exact ((hcoord _).sub (hcoord _))
      · simp only [hc, ite_false]
        exact measurable_const
    have hlast : Measurable (fun p : (S → ℝ) × ℝ =>
        (if s (Fin.last k) = j then p.2 - p.1 j else 0)) := by
      by_cases hc : s (Fin.last k) = j
      · simp only [hc, ite_true]
        exact hret.sub (hcoord _)
      · simp only [hc, ite_false]
        exact measurable_const
    have heq : (fun p : (S → ℝ) × ℝ =>
          pathIncrement S T p.1 (⟨k, s, t⟩, p.2) j) = (fun p : (S → ℝ) × ℝ =>
          (∑ ℓ : Fin k, (if s ℓ.castSucc = j then
            p.1 (s ℓ.succ) - p.1 j else 0)) +
          (if s (Fin.last k) = j then p.2 - p.1 j else 0)) := rfl
    rw [heq]
    exact ((Finset.measurable_sum _ (fun ℓ _ => hterm ℓ)).add hlast)
  have hF : ∀ j : S, Measurable (fun z : Skel S T × ((S → ℝ) × ℝ) =>
      pathIncrement S T z.2.1 (z.1, z.2.2) j) := by
    intro j
    exact @measurable_from_prod_countable_right _ _ _ _ _ _ hCount hSing _
      (fun sk => hsec j sk)
  have hComp : Measurable (fun p : (S → ℝ) × Episode S T =>
      ((p.2.1 : Skel S T), (p.1, p.2.2))) := by
    apply Measurable.prodMk
    · exact (measurable_fst.comp measurable_snd)
    · apply Measurable.prodMk
      · exact measurable_fst
      · exact (measurable_snd.comp measurable_snd)
  have hbase := (hF i).comp hComp
  simpa [Function.comp_def, Prod.mk.eta] using hbase

/-- Pointwise majorant for the frozen-table increment at fixed `i`.

Each of the `k` internal marked differences is at most `2 * ‖v‖`, while the
single terminal contribution is at most `|y| + ‖v‖`; visits to the same state
are preserved and the terminal outcome is charged exactly once. -/
theorem abs_frozen_increment_le [Fintype S] (v : S → ℝ) (e : Episode S T)
    (i : S) :
    |pathIncrement S T v e i| ≤
      2 * ‖v‖ * (episodeLength S T e.1 : ℝ) + |returnCoord S T e| := by
  classical
  obtain ⟨sk, y⟩ := e
  obtain ⟨k, s, t⟩ := sk
  have heq : pathIncrement S T v (⟨k, s, t⟩, y) i =
      (∑ ℓ : Fin k, (if s ℓ.castSucc = i then
        v (s ℓ.succ) - v i else 0)) +
      (if s (Fin.last k) = i then y - v i else 0) := rfl
  have hLen : episodeLength S T (⟨k, s, t⟩ : Skel S T) = k + 1 := rfl
  have hRet : returnCoord S T (⟨k, s, t⟩, y) = y := rfl
  rw [heq, hLen, hRet]
  have hvbound : ∀ a, |v a| ≤ ‖v‖ := fun a => by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v a)
  have hbd : ∀ ℓ : Fin k,
      |(if s ℓ.castSucc = i then v (s ℓ.succ) - v i else 0)| ≤ 2 * ‖v‖ := by
    intro ℓ
    by_cases hc : s ℓ.castSucc = i
    · simp only [hc, ite_true, sub_eq_add_neg]
      calc |v (s ℓ.succ) + -(v i)|
          ≤ |v (s ℓ.succ)| + |-(v i)| := abs_add_le _ _
        _ ≤ ‖v‖ + ‖v‖ :=
            add_le_add (hvbound _) (by simpa only [abs_neg] using hvbound _)
        _ = 2 * ‖v‖ := by ring
    · simp only [hc, ite_false, abs_zero]
      positivity
  have hlast : |(if s (Fin.last k) = i then y - v i else 0)| ≤
      |y| + ‖v‖ := by
    by_cases hc : s (Fin.last k) = i
    · simp only [hc, ite_true, sub_eq_add_neg]
      calc |y + -(v i)| ≤ |y| + |-(v i)| := abs_add_le _ _
        _ = |y| + |v i| := by simp only [abs_neg]
        _ ≤ |y| + ‖v‖ := add_le_add (le_refl |y|) (hvbound i)
    · simp only [hc, ite_false, abs_zero]
      exact add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hsum : (∑ _ℓ : Fin k, (2 * ‖v‖)) = (k : ℝ) * (2 * ‖v‖) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc |(∑ ℓ : Fin k, (if s ℓ.castSucc = i then
          v (s ℓ.succ) - v i else 0)) +
        (if s (Fin.last k) = i then y - v i else 0)|
        ≤ |(∑ ℓ : Fin k, (if s ℓ.castSucc = i then
            v (s ℓ.succ) - v i else 0))| +
          |(if s (Fin.last k) = i then y - v i else 0)| :=
        abs_add_le _ _
      _ ≤ (∑ ℓ : Fin k, |(if s ℓ.castSucc = i then
            v (s ℓ.succ) - v i else 0)|) + (|y| + ‖v‖) := by
          apply add_le_add _ hlast
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ _ℓ : Fin k, (2 * ‖v‖)) + (|y| + ‖v‖) :=
          add_le_add (Finset.sum_le_sum (fun ℓ _ => hbd ℓ))
            (le_refl (|y| + ‖v‖))
      _ ≤ 2 * ‖v‖ * (((k + 1 : ℕ)) : ℝ) + |y| := by
          rw [hsum]
          push_cast
          nlinarith [norm_nonneg v]

/-- Square-integrability of the frozen past-table increment on the stream.

The past table is genuinely random and only past-measurable, the current
episode is genuinely random and fresh, and length and terminal return may be
correlated. The product of the past sup norm with the fresh length is `L^2`
by independence, the fresh terminal part is `L^2` by measure preservation,
and the pointwise majorant transfers `L^2` to the increment itself. -/
theorem frozen_increment_memLp_two_of_past_table [Fintype S] [Countable T]
    (μ : Measure (Episode S T)) [IsProbabilityMeasure μ] (n : ℕ)
    (i : S) (X : (ℕ → Episode S T) → S → ℝ)
    (hXmeas : @Measurable _ _ (preEpisodeMeas S T n) _ X)
    (hX2 : MemLp X 2 (Measure.infinitePi (fun _ : ℕ => μ)))
    (hL2 : MemLp (fun e : Episode S T => (episodeLength S T e.1 : ℝ)) 2 μ)
    (hR2 : MemLp (returnCoord S T) 2 μ) :
    MemLp (fun ω : ℕ → Episode S T =>
      pathIncrement S T (X ω) (ω n) i)
      2 (Measure.infinitePi (fun _ : ℕ => μ)) := by
  classical
  let P : Measure (ℕ → Episode S T) := Measure.infinitePi (fun _ : ℕ => μ)
  have hle : preEpisodeMeas S T n ≤
      (MeasurableSpace.pi : MeasurableSpace (ℕ → Episode S T)) := by
    apply iSup_le
    intro k
    exact (measurable_pi_apply (k : ℕ)).comap_le
  have hXamb : @Measurable _ _
      (MeasurableSpace.pi : MeasurableSpace (ℕ → Episode S T)) _ X :=
    hXmeas.mono hle le_rfl
  have hEv : Measurable (fun ω : ℕ → Episode S T => ω n) :=
    measurable_pi_apply n
  have hJoint : Measurable (fun ω : ℕ → Episode S T =>
      ((X ω), (ω n))) :=
    hXamb.prodMk hEv
  have hIncMeas : Measurable (fun ω : ℕ → Episode S T =>
      pathIncrement S T (X ω) (ω n) i) :=
    (measurable_joint_frozen_increment S T i).comp hJoint
  have hAES : AEStronglyMeasurable (fun ω : ℕ → Episode S T =>
      pathIncrement S T (X ω) (ω n) i) P :=
    hIncMeas.aestronglyMeasurable
  have hXnormMeas : @Measurable _ _ (preEpisodeMeas S T n) _
      (fun ω => ‖X ω‖) :=
    @Measurable.norm (S → ℝ) (ℕ → Episode S T) _ _ _
      (preEpisodeMeas S T n) X hXmeas
  have hXnorm2 : MemLp (fun ω : ℕ → Episode S T => ‖X ω‖) 2 P := hX2.norm
  have hlenMap : Measurable (fun sk : Skel S T =>
      (episodeLength S T sk : ℝ)) := measurable_from_top
  have hLmeas : Measurable
      (fun e : Episode S T => (episodeLength S T e.1 : ℝ)) :=
    hlenMap.comp (measurable_fst : Measurable (Prod.fst : Episode S T → Skel S T))
  have hProd : MemLp (fun ω : ℕ → Episode S T =>
      ‖X ω‖ * (episodeLength S T (ω n).1 : ℝ)) 2 P :=
    memLp_two_preEpisode_mul_current S T μ n hXnormMeas hXnorm2 hLmeas hL2
  have hTwice : MemLp (fun ω : ℕ → Episode S T =>
      2 * ‖X ω‖ * (episodeLength S T (ω n).1 : ℝ)) 2 P := by
    have h2 : MemLp (fun ω : ℕ → Episode S T =>
        (2 : ℝ) * (‖X ω‖ * (episodeLength S T (ω n).1 : ℝ))) 2 P :=
      hProd.const_mul 2
    simpa [mul_assoc] using h2
  have hMap : Measure.map (fun ω : ℕ → Episode S T => ω n) P = μ := by
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => μ) n
    simpa [P] using h
  have hMP : MeasurePreserving (fun ω : ℕ → Episode S T => ω n) P μ :=
    ⟨hEv, hMap⟩
  have hRfresh : MemLp (fun ω : ℕ → Episode S T =>
      returnCoord S T (ω n)) 2 P :=
    hR2.comp_measurePreserving hMP
  have hRabs : MemLp (fun ω : ℕ → Episode S T =>
      |returnCoord S T (ω n)|) 2 P := by
    have h := hRfresh.norm
    simpa [Real.norm_eq_abs] using h
  have hMaj : MemLp (fun ω : ℕ → Episode S T =>
      (2 * ‖X ω‖ * (episodeLength S T (ω n).1 : ℝ) +
        |returnCoord S T (ω n)|)) 2 P :=
    hTwice.add hRabs
  apply hMaj.mono' hAES
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_frozen_increment_le S T (X ω) (ω n) i

/-- Deterministic variance bound for one frozen table.

The squared increment is bounded by a deterministic linear
combination of the squared length and the squared return,
so the variance is bounded by the corresponding integrals. -/
theorem variance_frozen_increment_le [Fintype S]
    [Countable T] (v : S → ℝ) (i : S)
    (μ : Measure (Episode S T))
    [IsProbabilityMeasure μ]
    (hL2 : MemLp (fun e : Episode S T =>
      (episodeLength S T e.1 : ℝ)) 2 μ)
    (hR2 : MemLp (returnCoord S T) 2 μ) :
    variance (fun e : Episode S T =>
      pathIncrement S T v e i) μ ≤
      2 * (∫ e, (returnCoord S T e) ^ 2 ∂μ) +
        8 * ‖v‖ ^ 2 * (∫ e,
          (episodeLength S T e.1 : ℝ) ^ 2 ∂μ) := by
  classical
  have hg : Measurable (fun e : Episode S T =>
      pathIncrement S T v e i) :=
    (measurable_joint_frozen_increment S T i).comp
      (measurable_const.prodMk measurable_id)
  have hgAE : AEStronglyMeasurable (fun e : Episode S T =>
      pathIncrement S T v e i) μ :=
    hg.aestronglyMeasurable
  have hpt : ∀ e : Episode S T,
      (pathIncrement S T v e i) ^ 2 ≤
        8 * ‖v‖ ^ 2 *
          (episodeLength S T e.1 : ℝ) ^ 2 +
          2 * (returnCoord S T e) ^ 2 := by
    intro e
    have h1 := abs_frozen_increment_le S T v e i
    set A := 2 * ‖v‖ *
      (episodeLength S T e.1 : ℝ) with hA
    set B := |returnCoord S T e| with hB
    have hA0 : 0 ≤ A := by
      positivity
    have hlow : -(A + B) ≤
        |pathIncrement S T v e i| := by
      have hAB : 0 ≤ A + B :=
        add_nonneg hA0 (abs_nonneg _)
      exact le_trans
        (neg_nonpos.mpr hAB)
        (abs_nonneg _)
    have hsq : |pathIncrement S T v e i| ^ 2 ≤
        (A + B) ^ 2 :=
      sq_le_sq' hlow h1
    have h2 : (A + B) ^ 2 ≤
        2 * A ^ 2 + 2 * B ^ 2 := by
      nlinarith [sq_nonneg (A - B)]
    have hLHS : |pathIncrement S T v e i| ^ 2 =
        (pathIncrement S T v e i) ^ 2 := by
      exact sq_abs _
    have hB2 : B ^ 2 =
        (returnCoord S T e) ^ 2 := by
      simp [hB, sq_abs]
    have hA2 : 2 * A ^ 2 =
        8 * ‖v‖ ^ 2 *
          (episodeLength S T e.1 : ℝ) ^ 2 := by
      simp [hA]
      ring
    linarith
  have hLsq : Integrable (fun e : Episode S T =>
      (episodeLength S T e.1 : ℝ) ^ 2) μ :=
    hL2.integrable_sq
  have hRsq : Integrable (fun e : Episode S T =>
      (returnCoord S T e) ^ 2) μ :=
    hR2.integrable_sq
  have hh : Integrable (fun e : Episode S T =>
      8 * ‖v‖ ^ 2 *
        (episodeLength S T e.1 : ℝ) ^ 2 +
        2 * (returnCoord S T e) ^ 2) μ :=
    (hLsq.const_mul _).add (hRsq.const_mul _)
  have hg2meas : Measurable (fun e : Episode S T =>
      (pathIncrement S T v e i) ^ 2) :=
    hg.pow_const (2 : ℕ)
  have hg2 : Integrable (fun e : Episode S T =>
      (pathIncrement S T v e i) ^ 2) μ := by
    apply hh.mono' hg2meas.aestronglyMeasurable
    filter_upwards with e
    rw [Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    exact hpt e
  have hvar := variance_le_expectation_sq hgAE
  have hvar' : variance (fun e : Episode S T =>
      pathIncrement S T v e i) μ ≤
      ∫ e, (pathIncrement S T v e i) ^ 2 ∂μ := by
    simpa only [Pi.pow_apply] using hvar
  have hmono : (∫ e, (pathIncrement S T v e i) ^ 2 ∂μ) ≤
      (∫ e, (8 * ‖v‖ ^ 2 *
        (episodeLength S T e.1 : ℝ) ^ 2 +
        2 * (returnCoord S T e) ^ 2) ∂μ) := by
    apply integral_mono hg2 hh
    intro e
    exact hpt e
  have hsplit : (∫ e, (8 * ‖v‖ ^ 2 *
      (episodeLength S T e.1 : ℝ) ^ 2 +
      2 * (returnCoord S T e) ^ 2) ∂μ) =
      8 * ‖v‖ ^ 2 * (∫ e,
        (episodeLength S T e.1 : ℝ) ^ 2 ∂μ) +
        2 * (∫ e,
          (returnCoord S T e) ^ 2 ∂μ) := by
    rw [integral_add (hLsq.const_mul _)
      (hRsq.const_mul _)]
    rw [integral_const_mul, integral_const_mul]
  have hle : variance (fun e : Episode S T =>
      pathIncrement S T v e i) μ ≤
      (∫ e, (8 * ‖v‖ ^ 2 *
        (episodeLength S T e.1 : ℝ) ^ 2 +
        2 * (returnCoord S T e) ^ 2) ∂μ) :=
    le_trans hvar' hmono
  rw [hsplit] at hle
  simpa only [add_comm] using hle

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
