/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.Pharmacodynamics
public import Domains.Biology.Biophysics.CombinationIndex
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Loewe additivity for a sham combination

`loeweAdditivity_shamCombination`
identifies the unique interior effect with combination index one for two nonnegative
sham doses with positive sum, a positive half-saturation and Hill exponent, and an
upper response strictly above the baseline. It also gives the normalized response
and inverse-dose formulas.

## Main results

* `loeweAdditivity_shamCombination`:
  the Loewe reference effect is the response at the pooled dose.

## References

* B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy
  in complex dose-response landscapes using an interaction potency model", Computational
  and Structural Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (10)–(11),
  the text following Equation (11) and Figure 1B, https://doi.org/10.1016/j.csbj.2015.09.001.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LoeweShamCombination

open MathlibExt.Biology.Biophysics.Pharmacodynamics
open Domains.Biology.Biophysics.CombinationIndex

/-- **Loewe additivity for a sham combination.** Let $E_{\min} < E_{\max}$, $m > 0$ and
$\lambda > 0$. Both agents have the same Hill response
$f(C) = E_{\min} + (E_{\max} - E_{\min}) (C/m)^\lambda / (1 + (C/m)^\lambda)$
for $C \ge 0$, and inverse dose
$X(y) = m ((y - E_{\min}) / (E_{\max} - y))^{1/\lambda}$
for $E_{\min} < y < E_{\max}$, represented by `response` and `inverseConcentration`
with maximal increment $E_{\max} - E_{\min}$.

For $x_1, x_2 \ge 0$ with $x_1 + x_2 > 0$, the pooled response $f(x_1 + x_2)$ lies
strictly between $E_{\min}$ and $E_{\max}$ and is the unique effect in this interval
whose combination index is one, equivalently $x_1/X(y) + x_2/X(y) = 1$.
Thus the Loewe reference effect is the single-agent response at the pooled dose,
$E_{\min} + (E_{\max} - E_{\min}) ((x_1+x_2)/m)^\lambda /
(1 + ((x_1+x_2)/m)^\lambda)$.

Source: B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy
in complex dose-response landscapes using an interaction potency model", Computational
and Structural Biotechnology Journal 13 (2015), 504–513, Section 2.1, Equations (10)–(11),
the text following Equation (11) and Figure 1B, https://doi.org/10.1016/j.csbj.2015.09.001. -/
public theorem loeweAdditivity_shamCombination
    (Emin Emax m lambda x1 x2 : ℝ)
    (hRange : Emin < Emax) (hm : 0 < m) (hLambda : 0 < lambda)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hPooled : 0 < x1 + x2) :
    let f := response Emin (Emax - Emin) m lambda
    let X := inverseConcentration Emin (Emax - Emin) m lambda
    let x : Fin 2 → ℝ := ![x1, x2]
    (∀ C : ℝ, 0 ≤ C →
      f C = Emin + (Emax - Emin) * ((C / m) ^ lambda / (1 + (C / m) ^ lambda))) ∧
    (∀ y ∈ Set.Ioo Emin Emax,
      X y = m * ((y - Emin) / (Emax - y)) ^ (1 / lambda)) ∧
    f (x1 + x2) ∈ Set.Ioo Emin Emax ∧
    combinationIndex (fun _ => X) x (f (x1 + x2)) = 1 ∧
    (∀ y ∈ Set.Ioo Emin Emax,
      combinationIndex (fun _ => X) x y = 1 ↔ y = f (x1 + x2))
    := by
  dsimp only
  let f := response Emin (Emax - Emin) m lambda
  let X := inverseConcentration Emin (Emax - Emin) m lambda
  have hDelta : 0 < Emax - Emin := sub_pos.mpr hRange
  have hTop : Emin + (Emax - Emin) = Emax := by ring
  have hFormula (C : ℝ) (hC : 0 ≤ C) :
      f C = Emin + (Emax - Emin) * ((C / m) ^ lambda / (1 + (C / m) ^ lambda)) := by
    have hScale := response_scale (E0 := Emin) (Emax := Emax - Emin)
      (K := 1) (h := lambda) (C := C / m) (s := m)
      (by norm_num) hLambda (div_nonneg hC hm.le) hm
    have hMul : m * (C / m) = C := by field_simp
    simpa only [f, mul_one, hMul, response_eq, Real.one_rpow] using hScale
  have hInverse (y : ℝ) (_hy : y ∈ Set.Ioo Emin Emax) :
      X y = m * ((y - Emin) / (Emax - y)) ^ (1 / lambda) := by
    simp only [X, inverseConcentration, hTop]
  have hMono : StrictMonoOn f (Set.Ici 0) := response_strictMonoOn hm hLambda hDelta
  have hInterior : f (x1 + x2) ∈ Set.Ioo Emin Emax := by
    constructor
    · have hStrict := hMono (by exact le_rfl) hPooled.le hPooled
      have hZero : f 0 = Emin := response_at_zero hm hLambda hDelta.le
      rwa [hZero] at hStrict
    · have hPow : 0 < ((x1 + x2) / m) ^ lambda :=
        Real.rpow_pos_of_pos (div_pos hPooled hm) lambda
      have hFrac : ((x1 + x2) / m) ^ lambda /
          (1 + ((x1 + x2) / m) ^ lambda) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      have hUpper := mul_lt_mul_of_pos_left hFrac hDelta
      rw [hFormula (x1 + x2) (add_nonneg hx1 hx2)]
      linarith
  have hPositive (y : ℝ) (hy : y ∈ Set.Ioo Emin Emax) : 0 < X y := by
    rw [hInverse y hy]
    exact mul_pos hm (Real.rpow_pos_of_pos
      (div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)) _)
  have hResponse (y : ℝ) (hy : y ∈ Set.Ioo Emin Emax) : f (X y) = y := by
    exact response_inverseConcentration hm hLambda hDelta hy.1 (by simpa [hTop] using hy.2)
  have hPooledInverse : X (f (x1 + x2)) = x1 + x2 := by
    apply hMono.injOn (hPositive _ hInterior).le hPooled.le
    exact hResponse _ hInterior
  have hIndex (y : ℝ) :
      combinationIndex (fun _ => X) ![x1, x2] y = (x1 + x2) / X y := by
    simp only [combinationIndex, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_div]
  have hAdditive : combinationIndex (fun _ => X) ![x1, x2] (f (x1 + x2)) = 1 := by
    rw [hIndex, hPooledInverse, div_self hPooled.ne']
  refine ⟨hFormula, hInverse, hInterior, hAdditive, ?_⟩
  intro y hy
  constructor
  · intro hCI
    rw [hIndex] at hCI
    have hDose : x1 + x2 = X y := (div_eq_one_iff_eq (hPositive y hy).ne').mp hCI
    rw [← hResponse y hy, ← hDose]
  · intro hEffect
    rw [hEffect]
    exact hAdditive

end Domains.Biology.Biophysics.LoeweShamCombination
