/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Rewinding
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Rewinding with bounded challenge atoms

Given a probability measure on the shared state, take a finite challenge type with decidable
equality. The challenge masses and conditional success probabilities are measurable in the
state for each challenge. If almost surely each conditional challenge atom is bounded by `κ`,
the one-run success probability `ε` and the probability `δ` of two successes with different
challenges satisfy `ε ^ 2 - κ * ε ≤ δ` and `ε ≤ κ + √δ`. The trials are independent given the state.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
  version 0.6, January 2023, §19.1, Lemma 19.2 (pp. 758–759), and Exercise 19.5(a) (p. 810),
  https://toc.cryptobook.us/book.pdf.
  The bounded-atom extension follows the proof sketch in the roadmap article
  *Rewinding lemma for challenge laws with bounded atoms*.
* `CSLibExt.Crypto.Framework.Rewinding`, `sq_sub_div_card_le_winProb_rewind`, is the uniform,
  deterministic-answer case; the proof here uses the same conditioning argument.
-/

public section

namespace Cslib.Crypto.Framework

open MeasureTheory

/-- **Rewinding lemma for challenge laws with bounded atoms.** Draw a shared state from a
probability measure `X`. For each state `s`, `C s` is a law on a finite challenge type `T` with
decidable equality, and `G s t` is the law of the success bit after answering challenge `t`.
For each `t`, its challenge mass and conditional success probability are measurable in `s`.
Assume that for `X`-almost every `s` every challenge atom of `C s` has mass at most `κ`.
Then `ε ^ 2 - κ * ε ≤ δ` and `ε ≤ κ + √δ`, where `ε` is the one-run success probability and `δ`
is the probability of two successes with distinct challenges. Both draws of the challenge and
success bit are independent across the two runs conditional on the shared state; the success bit
within each run may depend on the challenge. Describing the answer only through its success bit
requires no discreteness assumption on the answers or the state.

This extends the uniform-challenge results of Dan Boneh and Victor Shoup, *A Graduate Course in
Applied Cryptography*, version 0.6, §19.1, Lemma 19.2 and Exercise 19.5(a), to state-dependent
challenge and success laws; uniform challenges give `κ = 1 / Fintype.card T`. -/
theorem sq_sub_mul_le_winProb_rewind_of_atom_le {S T : Type*} [MeasurableSpace S]
    [Fintype T] [DecidableEq T] (X : Measure S) [IsProbabilityMeasure X]
    (C : S → PMF T) (G : S → T → PMF Bool) (κ : ℝ)
    (hC : ∀ t, Measurable fun s => (C s t).toReal)
    (hG : ∀ t, Measurable fun s => winProb (G s t))
    (hκ : ∀ᵐ s ∂X, ∀ t, (C s t).toReal ≤ κ) :
    let w := fun s t => (C s t).toReal * winProb (G s t)
    let g := fun s => ∑ t, w s t
    let r := fun s => ∑ t, ∑ t' ∈ Finset.univ.erase t, w s t * w s t'
    let ε := ∫ s, g s ∂X
    let δ := ∫ s, r s ∂X
    ε ^ 2 - κ * ε ≤ δ ∧ ε ≤ κ + Real.sqrt δ := by
  intro w g r ε δ
  have hw (s : S) (t : T) : 0 ≤ w s t := mul_nonneg ENNReal.toReal_nonneg (winProb_nonneg _)
  have hw_le (s : S) (t : T) : w s t ≤ (C s t).toReal :=
    mul_le_of_le_one_right ENNReal.toReal_nonneg (winProb_le_one _)
  have hg0 (s : S) : 0 ≤ g s := Finset.sum_nonneg fun t _ => hw s t
  have hg1 (s : S) : g s ≤ 1 := calc
    g s ≤ ∑ t, (C s t).toReal := Finset.sum_le_sum fun t _ => hw_le s t
    _ = ∑' t : T, (C s t).toReal := by rw [tsum_fintype]
    _ = 1 := by
      rw [← ENNReal.tsum_toReal_eq (C s).apply_ne_top, (C s).tsum_coe, ENNReal.toReal_one]
  have hr0 (s : S) : 0 ≤ r s :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ => mul_nonneg (hw s t) (hw s t')
  -- Remove the diagonal from each row of the product of the two conditional success sums.
  have hr (s : S) : r s = ∑ t, w s t * (g s - w s t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact eq_sub_iff_add_eq.mpr (Finset.sum_erase_add _ _ (Finset.mem_univ t))
  have hr1 (s : S) : r s ≤ 1 := calc
    r s = ∑ t, w s t * (g s - w s t) := hr s
    _ ≤ ∑ t, w s t * g s := Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (sub_le_self _ (hw s t)) (hw s t)
    _ = g s ^ 2 := by rw [← Finset.sum_mul, pow_two]
    _ ≤ 1 := pow_le_one₀ (hg0 s) (hg1 s)
  have hpair : ∀ᵐ s ∂X, g s ^ 2 - κ * g s ≤ r s := hκ.mono fun s hs => calc
    g s ^ 2 - κ * g s = ∑ t, w s t * (g s - κ) := by
      rw [← Finset.sum_mul, ← show g s = ∑ t, w s t from rfl]
      ring
    _ ≤ r s := by
      rw [hr]
      exact Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_left ((hw_le s t).trans (hs t)) _) (hw s t)
  have mw (t : T) : Measurable fun s => w s t := (hC t).mul (hG t)
  have mg : Measurable g := Finset.measurable_sum _ fun t _ => mw t
  have mr : Measurable r := Finset.measurable_sum _ fun t _ =>
    Finset.measurable_sum _ fun t' _ => (mw t).mul (mw t')
  have ig : Integrable g X := Integrable.of_mem_Icc 0 1 mg.aemeasurable <|
    Filter.Eventually.of_forall fun s => ⟨hg0 s, hg1 s⟩
  have ir : Integrable r X := Integrable.of_mem_Icc 0 1 mr.aemeasurable <|
    Filter.Eventually.of_forall fun s => ⟨hr0 s, hr1 s⟩
  have ig2 : Integrable (fun s => g s ^ 2) X :=
    Integrable.of_mem_Icc 0 1 (mg.pow_const 2).aemeasurable <|
      Filter.Eventually.of_forall fun s => ⟨sq_nonneg _, pow_le_one₀ (hg0 s) (hg1 s)⟩
  have hj : ε ^ 2 ≤ ∫ s, g s ^ 2 ∂X := by
    have hc : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ 2) := by
      simpa only [Real.rpow_natCast] using convexOn_rpow (p := ((2 : ℕ) : ℝ)) (by norm_num)
    exact hc.map_integral_le ((continuous_id.pow 2).continuousOn) isClosed_Ici
      (Filter.Eventually.of_forall hg0) ig ig2
  have hi := integral_mono_ae (ig2.sub (ig.const_mul κ)) ir hpair
  change (∫ s, g s ^ 2 - κ * g s ∂X) ≤ δ at hi
  rw [integral_sub ig2 (ig.const_mul κ), integral_const_mul] at hi
  have hbound := (sub_le_sub_right hj (κ * ε)).trans hi
  refine ⟨hbound, ?_⟩
  obtain ⟨s, hs⟩ := hκ.exists
  obtain ⟨t, _⟩ := (C s).support_nonempty
  have hκ0 := ENNReal.toReal_nonneg.trans (hs t)
  have hδ0 : 0 ≤ δ := integral_nonneg hr0
  by_contra! h
  have hroot := Real.sqrt_nonneg δ
  have hsq := Real.sq_sqrt hδ0
  have hmul := mul_pos (show 0 < ε - κ - Real.sqrt δ by linarith)
    (show 0 < ε + Real.sqrt δ by linarith)
  have hκroot := mul_nonneg hκ0 hroot
  nlinarith only [hmul, hκroot, hsq, hbound]

end Cslib.Crypto.Framework
