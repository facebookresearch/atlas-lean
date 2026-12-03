/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Volume of a staircase region

For a natural number $t$ and real numbers $c,n$ with $0 \le c$ and $ct \le n$, a product of
intervals gives a lower bound on the volume of the staircase region. In dimension zero, the
product has volume $1$.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Lemma 4.8 (p. 20), explicit lower bound. <https://math.colgate.edu/~integers/y1/y1.pdf>
-/

namespace MetaMathlibExt

/-- **Lower bound on the volume of a staircase region.** Let $t$ be a natural number and let
$c, n$ be real numbers with $c \ge 0$ and $ct \le n$. Let $X \subseteq \mathbb{R}^t$ be the set of
points $y = (y_0, \dots, y_{t-1})$ such that $y_i < n - ic$ for every $i$, $y_{i+1} + c < y_i$ for
every $i < t - 1$, and $y_{t-1} > 0$ if $t \ge 1$. Then the $t$-dimensional Lebesgue measure of
$X$ is at least $(n/t - c)^t$, where $n/t$ is read as $0$ when $t = 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 4.8
(`integers-2024-A1-lem-4-8`), the explicit bound. -/
public theorem volume_staircase_simplex_ge {t : ℕ} {c n : ℝ} (hc : 0 ≤ c)
    (hn : c * t ≤ n) :
    ENNReal.ofReal ((n / t - c) ^ t) ≤
      MeasureTheory.volume {y : Fin t → ℝ | (∀ i : Fin t, y i < n - (i : ℕ) * c) ∧
        (∀ i : Fin t, (i : ℕ) + 1 = t → 0 < y i) ∧
        ∀ i j : Fin t, (j : ℕ) = (i : ℕ) + 1 → y j + c < y i} := by
  let d : ℝ := n / t
  let cut (r : ℝ) := (t - r) * d
  let box := Set.univ.pi fun i : Fin t => Set.Ioo (cut ((i : ℕ) + 1)) (cut (i : ℕ) - c)
  have hvol : MeasureTheory.volume box = ENNReal.ofReal ((d - c) ^ t) := by
    rw [show box = Set.univ.pi _ from rfl, Real.volume_pi_Ioo]
    have hwidth (i : Fin t) : cut (i : ℕ) - c - cut ((i : ℕ) + 1) = d - c := by
      dsimp [cut]
      ring
    simp only [hwidth, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases ht : t = 0
    · simp [ht]
    · have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
      exact (ENNReal.ofReal_pow (sub_nonneg.mpr ((le_div_iff₀ ht').2 hn)) t).symm
  rw [← hvol]
  apply MeasureTheory.measure_mono
  intro y hy
  have hcoord (i : Fin t) : cut ((i : ℕ) + 1) < y i ∧ y i < cut (i : ℕ) - c :=
    Set.mem_univ_pi.mp hy i
  refine ⟨fun i => ?_, fun i hi => ?_, fun i j hij => ?_⟩
  · have ht : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
    have hcd : c ≤ d := (le_div_iff₀ ht).2 hn
    have htd : (t : ℝ) * d = n := by dsimp [d]; field_simp
    calc
      y i < cut (i : ℕ) - c := (hcoord i).2
      _ = n - (i : ℕ) * d - c := by dsimp [cut]; rw [sub_mul, htd]
      _ ≤ n - (i : ℕ) * c := by
        linarith [mul_le_mul_of_nonneg_left hcd (Nat.cast_nonneg (i : ℕ))]
  · have hi' : ((i : ℕ) : ℝ) + 1 = t := by exact_mod_cast hi
    simpa [cut, hi'] using (hcoord i).1
  · have hij' : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by exact_mod_cast hij
    linarith [(hcoord j).2, (hcoord i).1, congrArg cut hij']

end MetaMathlibExt
