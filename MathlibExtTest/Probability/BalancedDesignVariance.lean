/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BalancedDesignVariance
import Mathlib.Tactic

/-!
# Four individuals sampled two at a time

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.3, Algorithm 2.24, p. 24, estimates an oracle mean. The
contrast between this clustered subset design and simple random sampling is derived here.
-/

open Finset MathlibExt.Probability.BalancedDesignVariance

namespace MathlibExtTest.BalancedDesignVariance

/-- **Fair but not minimax on two marked individuals.** Draw either pair $01$ or $23$ with
probability one half. Marking $01$ gives risk $1/4$; marking $02$ gives zero. The average
over all six marked pairs is $1/12$, exactly the simple design's risk on each pair.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.4, Proposition 3.28, p. 68, assumes pairwise independence.
Here equal first-order inclusion permits nonconstant pair risks, as calculated below. -/
public theorem clusters :
    let L : Finset (Fin 4) := {0, 1}
    let R : Finset (Fin 4) := {2, 3}
    let w (S : Finset (Fin 4)) : ℝ := if S = L ∨ S = R then 1 / 2 else 0
    Fair 2 w ∧ risk 2 w L = 1 / 4 ∧ risk 2 w {0, 2} = 0 ∧
      avg 2 (simple 2) (risk 2 w) = 1 / 12 := by
  intro L R w
  have ev (f : Finset (Fin 4) → ℝ) : avg 2 w f = (f L + f R) / 2 := by
    have he (S) : w S * f S = (if S = L then f L / 2 else 0) + (if S = R then f R / 2 else 0) := by
      have hne : L ≠ R := by decide
      by_cases hl : S = L <;> by_cases hr : S = R <;> simp_all [w] <;> ring
    unfold avg; simp_rw [he, sum_add_distrib]
    simp [show L.card = 2 by decide, show R.card = 2 by decide]; ring
  have hw : Fair 2 w := by
    refine ⟨fun S _ ↦ by dsimp [w]; split_ifs <;> norm_num, ?_, fun i ↦ ?_⟩
    · simpa [avg] using (ev (fun _ ↦ 1))
    · unfold inc; rw [ev]; fin_cases i <;> norm_num [L, R]
  refine ⟨hw, ?_, ?_, ?_⟩
  · rw [risk, ev]; norm_num [L, R]
  · rw [risk, ev]; norm_num [L, R]
  · rw [average (by decide) (by decide) (by decide) hw]; norm_num

/-- **Disjoint pairs among six individuals: fair, but not minimax at weight three.** Draw one
of the pairs $01$, $23$, $45$ with probability one third each. The design is fair, and marking
$012$ gives risk $1/6$, above the simple design's constant risk $1/10$ at $N=6$, $n=2$, $q=3$.
By `rigidity` some distinct pair therefore misses the simple-random-sampling inclusion rate;
conversely the simple design itself, which has that rate for every pair, has risk at most
$1/10$ on every weight-three population. -/
public theorem disjointPairs :
    let A : Finset (Fin 6) := {0, 1}
    let B : Finset (Fin 6) := {2, 3}
    let C : Finset (Fin 6) := {4, 5}
    let w (S : Finset (Fin 6)) : ℝ := if S = A ∨ S = B ∨ S = C then 1 / 3 else 0
    Fair 2 w ∧ risk 2 w {0, 1, 2} = 1 / 6 ∧
      (¬ ∀ i j : Fin 6, i ≠ j → inc 2 w {i, j} = (2 : ℝ) * (2 - 1) / ((6 : ℝ) * (6 - 1))) ∧
      ∀ T ∈ powersetCard 3 (univ : Finset (Fin 6)), risk 2 (simple 2) T ≤ 1 / 10 := by
  intro A B C w
  have ev (f : Finset (Fin 6) → ℝ) : avg 2 w f = (f A + f B + f C) / 3 := by
    have he (S) : w S * f S = (if S = A then f A / 3 else 0) + (if S = B then f B / 3 else 0) +
        (if S = C then f C / 3 else 0) := by
      have h1 : A ≠ B := by decide
      have h2 : A ≠ C := by decide
      have h3 : B ≠ C := by decide
      by_cases ha : S = A <;> by_cases hb : S = B <;> by_cases hc : S = C <;> simp_all [w] <;> ring
    unfold avg; simp_rw [he, sum_add_distrib]
    simp [show A.card = 2 by decide, show B.card = 2 by decide, show C.card = 2 by decide]; ring
  have hw : Fair 2 w := by
    refine ⟨fun S _ ↦ by dsimp [w]; split_ifs <;> norm_num, ?_, fun i ↦ ?_⟩
    · have h1 := ev (fun _ ↦ 1); simp only [avg, mul_one] at h1; rw [h1]; norm_num
    · unfold inc; rw [ev]; fin_cases i <;> norm_num [A, B, C]
  have hr : risk 2 w {0, 1, 2} = 1 / 6 := by rw [risk, ev]; norm_num [A, B, C]
  have rig := rigidity (I := Fin 6) (n := 2) (q := 3) (by decide) (by decide) (by decide)
    (by decide) hw
  have hs := simple_design (I := Fin 6) (n := 2) (by decide) (by decide)
  have rigS := rigidity (I := Fin 6) (n := 2) (q := 3) (by decide) (by decide) (by decide)
    (by decide) hs.1
  simp only [Fintype.card_fin] at rig rigS hs
  refine ⟨hw, hr, fun hb ↦ ?_, fun T hT ↦ ?_⟩
  · have hle := rig.mpr hb {0, 1, 2} (by decide)
    rw [hr] at hle; norm_num at hle
  · have hle := rigS.mpr hs.2 T hT
    norm_num at hle ⊢; linarith

end MathlibExtTest.BalancedDesignVariance
