/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteEntropy

/-! # Change in divergence on a finite alphabet -/

public section

namespace InformationTheory

open MeasureTheory Real
open scoped ENNReal

/-- For probability mass functions `p`, `q`, and `r` on a finite alphabet with measurable
singletons, suppose both `q` and `r` are positive everywhere `p` is positive. The decrease
in KL divergence in nats when replacing `q` by `r` is the `p`-average of `log (r / q)`;
a zero-mass atom contributes zero even when the log ratio is undefined in ordinary arithmetic.

Sources: Little and Sommer, *Learning and exploration in action-perception loops*, Eq. (6),
https://doi.org/10.3389/fncir.2013.00037 (single-row identity, here in natural units). -/
theorem toReal_klDiv_sub_toReal_klDiv {S : Type*} [fin : Fintype S] [mS : MeasurableSpace S]
    [singletons : MeasurableSingletonClass S] {p q r : PMF S}
    (hq : ∀ t, q t = 0 → p t = 0) (hr : ∀ t, r t = 0 → p t = 0) :
    (klDiv p.toMeasure q.toMeasure).toReal - (klDiv p.toMeasure r.toMeasure).toReal =
      ∑ t, (p t).toReal * log ((r t).toReal / (q t).toReal) := by
  rw [toReal_klDiv_toMeasure hq, toReal_klDiv_toMeasure hr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : p t = 0
  · simp [h]
  have hp' := ENNReal.toReal_ne_zero.mpr ⟨h, p.apply_ne_top t⟩
  have hq' := ENNReal.toReal_ne_zero.mpr ⟨fun hz ↦ h (hq t hz), q.apply_ne_top t⟩
  have hr' := ENNReal.toReal_ne_zero.mpr ⟨fun hz ↦ h (hr t hz), r.apply_ne_top t⟩
  rw [log_div hp' hq', log_div hp' hr', log_div hr' hq']
  ring

end InformationTheory
