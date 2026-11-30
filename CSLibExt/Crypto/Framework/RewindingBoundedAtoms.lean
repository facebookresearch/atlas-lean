/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Rewinding
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Rewinding with bounded challenge atoms

For a discrete state law and a finite challenge type with decidable equality, bound each challenge
atom by `κ` at every state in the support of the state law. With fresh randomized answers, the
one-run success probability `ε` and the probability `δ` of two successes on distinct challenges
from the same state satisfy `ε ^ 2 - κ * ε ≤ δ` and `ε ≤ κ + √δ`.
The two runs sample independently given the state.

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

private theorem winProb_bind_map_and (p q : PMF Bool) (d : Bool) :
    winProb (p.bind fun b => q.map fun b' => b && b' && d) =
      if d then winProb p * winProb q else 0 := by
  have mapFalse : q.map (fun _ => false) = PMF.pure false := PMF.map_const _ _
  cases d <;> simp [tsum_fintype, mapFalse, winProb]

/-- **Rewinding lemma for challenge laws with bounded atoms.** Draw the shared state `s` from `X`.
On the finite challenge type `T` with decidable equality, suppose each mass of `C s` is at most `κ`
whenever `s` belongs to `X.support`. For one run, draw `t` from `C s`, draw an answer from
`answer s t`, and test it with `ok s t`. Let `ε` be its success probability. Let `δ` be the
probability that two runs both succeed and have unequal challenges, when they are independent
conditional on the shared state (including fresh draws of both answers).
Then `ε ^ 2 - κ * ε ≤ δ` and `ε ≤ κ + √δ`.

This extends the uniform-challenge results of Dan Boneh and Victor Shoup, *A Graduate Course in
Applied Cryptography*, version 0.6, §19.1, Lemma 19.2 and Exercise 19.5(a), to state-dependent
challenge and answer laws; uniform challenges give `κ = 1 / Fintype.card T`. -/
theorem sq_sub_mul_le_winProb_rewind_of_atom_le {S T A : Type*} [Finite T] [DecidableEq T]
    (X : PMF S) (C : S → PMF T) (answer : S → T → PMF A) (ok : S → T → A → Bool)
    (κ : ℝ) (hκ : ∀ s ∈ X.support, ∀ t, (C s t).toReal ≤ κ) :
    let run := fun s t => (answer s t).map (ok s t)
    let one := fun s => (C s).bind (run s)
    let two := fun s => (C s).bind fun t => (C s).bind fun t' =>
      (run s t).bind fun b => (run s t').map fun b' => b && b' && decide (t ≠ t')
    let ε := winProb (X.bind one)
    let δ := winProb (X.bind two)
    ε ^ 2 - κ * ε ≤ δ ∧ ε ≤ κ + Real.sqrt δ := by
  intro run one two ε δ
  let g s := winProb (one s)
  let r s := winProb (two s)
  have hpair : ∀ s ∈ X.support, g s ^ 2 - κ * g s ≤ r s := by
    intro s hs
    let := Fintype.ofFinite T
    let w : T → ℝ := fun t => (C s t).toReal * winProb (run s t)
    have hg : g s = ∑ t, w t := by
      simp only [g, one, winProb_bind, tsum_fintype, w]
    have hw (t : T) : 0 ≤ w t := mul_nonneg ENNReal.toReal_nonneg (winProb_nonneg _)
    have hwκ (t : T) : w t ≤ κ :=
      (mul_le_of_le_one_right ENNReal.toReal_nonneg (winProb_le_one _)).trans (hκ s hs t)
    have hrow (t : T) : (∑ t', if t = t' then 0 else w t') = g s - w t := by
      have hsplit : (∑ t', ((if t = t' then 0 else w t') + (if t = t' then w t' else 0))) =
          g s := by
        rw [hg]
        refine Finset.sum_congr rfl fun t' _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_add_distrib] at hsplit
      simpa [eq_comm (a := t), eq_sub_iff_add_eq] using hsplit
    have hr : r s = ∑ t, w t * (g s - w t) := by
      simp only [r, two, winProb_bind (C s), tsum_fintype, winProb_bind_map_and]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hrow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      by_cases h : t = t' <;> simp [h, w, mul_left_comm, mul_assoc]
    calc
      g s ^ 2 - κ * g s = ∑ t, w t * (g s - κ) := by
        rw [← Finset.sum_mul, ← hg]
        ring
      _ ≤ r s := by
        rw [hr]
        exact Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (sub_le_sub_left (hwκ t) _) (hw t)
  -- Give the state type its discrete measurable space; no countability hypothesis is needed.
  let _ : MeasurableSpace S := ⊤
  have hint (F : S → PMF Bool) : Integrable (fun s => winProb (F s)) X.toMeasure :=
    Integrable.of_mem_Icc 0 1 (Measurable.of_discrete.aemeasurable) <|
      Filter.Eventually.of_forall fun _ => ⟨winProb_nonneg _, winProb_le_one _⟩
  have hε : ε = ∫ s, g s ∂X.toMeasure := by
    rw [X.integral_eq_tsum g (hint one)]
    exact winProb_bind X one
  have hδ : δ = ∫ s, r s ∂X.toMeasure := by
    rw [X.integral_eq_tsum r (hint two)]
    exact winProb_bind X two
  have hg2 : Integrable (fun s => g s ^ 2) X.toMeasure :=
    Integrable.of_mem_Icc 0 1 (Measurable.of_discrete.aemeasurable) <|
      Filter.Eventually.of_forall fun s => ⟨sq_nonneg _, pow_le_one₀ (winProb_nonneg (one s))
        (winProb_le_one (one s))⟩
  have hj : ε ^ 2 ≤ ∫ s, g s ^ 2 ∂X.toMeasure := by
    rw [hε]
    have hc : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ 2) := by
      simpa only [Real.rpow_natCast] using convexOn_rpow (p := ((2 : ℕ) : ℝ)) (by norm_num)
    exact hc.map_integral_le ((continuous_id.pow 2).continuousOn) isClosed_Ici
      (Filter.Eventually.of_forall fun s => winProb_nonneg (one s)) (hint one) hg2
  have hsupp : ∀ᵐ s ∂X.toMeasure, s ∈ X.support := by
    rw [ae_iff]
    exact (X.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete).2 disjoint_compl_right
  have hintsub := integral_mono_ae (hg2.sub ((hint one).const_mul κ)) (hint two)
    (hsupp.mono fun s hs => hpair s hs)
  change (∫ s, g s ^ 2 - κ * g s ∂X.toMeasure) ≤ ∫ s, r s ∂X.toMeasure at hintsub
  rw [integral_sub hg2 ((hint one).const_mul κ), integral_const_mul, ← hε, ← hδ] at hintsub
  have hbound := (sub_le_sub_right hj (κ * ε)).trans hintsub
  refine ⟨hbound, ?_⟩
  obtain ⟨s, hs⟩ := X.support_nonempty
  obtain ⟨t, _⟩ := (C s).support_nonempty
  have hκ0 := ENNReal.toReal_nonneg.trans (hκ s hs t)
  have hδ0 : 0 ≤ δ := winProb_nonneg _
  by_contra! h
  have hroot := Real.sqrt_nonneg δ
  have hsq := Real.sq_sqrt hδ0
  have hmul := mul_pos (show 0 < ε - κ - Real.sqrt δ by linarith)
    (show 0 < ε + Real.sqrt δ by linarith)
  have hκroot := mul_nonneg hκ0 hroot
  nlinarith only [hmul, hκroot, hsq, hbound]

end Cslib.Crypto.Framework
