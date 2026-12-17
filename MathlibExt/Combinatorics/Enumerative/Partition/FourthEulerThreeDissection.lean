/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import all MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Three-dissection of the fourth Euler product divided by the first

The analytic identity on the unit disk has three terms, one in each residue class modulo three.
Clear its nonzero Euler factors, then identify the two integer power series by their evaluations.
-/

namespace MetaMathlibExt

open PowerSeries QPochhammer one_div_f1_pow_four_eight_twelve_two_dissection

local notation "𝔣" => qEulerProduct

/-- **3-dissection of $f_4 / f_1$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_3^4 f_4 f_{18}^2 f_{36}^2 = f_1 f_3 f_{12} f_{18}^6 + q f_1 f_6^2 f_9^3 f_{36}^3 +
2 q^2 f_1 f_3 f_6 f_{18}^3 f_{36}^3$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_3^4 f_{18}^2 f_{36}^2$ shows that this is equivalent to
$f_4 / f_1 = f_{12} f_{18}^4 / (f_3^3 f_{36}^2) + q f_6^2 f_9^3 f_{36} / (f_3^4 f_{18}^2) +
2 q^2 f_6 f_{18} f_{36} / f_3^3$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 13 (`jis-2024-24.4.7-lem-13`). -/
public theorem f4_div_f1_dissection :
    𝔣 3 ^ 4 * 𝔣 4 * 𝔣 18 ^ 2 * 𝔣 36 ^ 2 =
      𝔣 1 * 𝔣 3 * 𝔣 12 * 𝔣 18 ^ 6
      + X * 𝔣 1 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 36 ^ 3
      + 2 * X ^ 2 * 𝔣 1 * 𝔣 3 * 𝔣 6 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3 := by
  let E (k : ℕ) (q : ℂ) := eulerFunction (q ^ k)
  have h (k : ℕ) (hk : k ≠ 0) : Represents (𝔣 k) (E k) := represents_euler k hk
  have two : Represents 2 (fun _ ↦ (2 : ℂ)) := by simpa using represents_const 2
  have h₁ := h 1 one_ne_zero
  have h₃ := h 3 (by decide)
  have h₆ := h 6 (by decide)
  have h₁₈ := h 18 (by decide)
  have h₃₆ := h 36 (by decide)
  have lhs := (h₃.pow 4).mul (h 4 (by decide)) |>.mul (h₁₈.pow 2) |>.mul (h₃₆.pow 2)
  have a := h₁.mul h₃ |>.mul (h 12 (by decide)) |>.mul (h₁₈.pow 6)
  have b := represents_X.mul h₁ |>.mul (h₆.pow 2) |>.mul ((h 9 (by decide)).pow 3)
    |>.mul (h₃₆.pow 3)
  have c := two.mul (represents_X.pow 2) |>.mul h₁ |>.mul h₃ |>.mul h₆ |>.mul (h₁₈.pow 3)
    |>.mul (h₃₆.pow 3)
  apply lhs.eq_of_eval ((a.add b).add c)
  intro q _ hq
  have small (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk
  have diag (k : ℕ) (hk : k ≠ 0) : qPochhammerInfRaw (q ^ k) (q ^ k) = E k q :=
    qPochhammerInfRaw_eq_eulerFunction (small k hk)
  have nz (k : ℕ) (hk : k ≠ 0) : E k q ≠ 0 := euler_ne (small k hk)
  have h1 : qPochhammerInfRaw q q = E 1 q := by simpa only [pow_one] using diag 1 one_ne_zero
  have eq := qPochhammer_three_dissection_ratio_four_one q hq
  simp only [h1, diag 3 (by decide), diag 4 (by decide), diag 6 (by decide), diag 9 (by decide),
    diag 12 (by decide), diag 18 (by decide), diag 36 (by decide)] at eq
  dsimp only [id_eq]
  field_simp [nz 1 (by decide), nz 3 (by decide), nz 18 (by decide), nz 36 (by decide)] at eq
  linear_combination eq

end MetaMathlibExt
