/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Gain from splitting a claim under constrained equal awards -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CappedAwardSplitFactor

open Finset

private theorem parts_ge {I : Type*} [Fintype I] (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (u : ℝ)
    (hu : 0 ≤ u) : min (∑ i, c i) u ≤ ∑ i, min (c i) u := by
  by_cases sat : ∃ i, u ≤ c i
  · obtain ⟨i, hi⟩ := sat; apply (min_le_right ..).trans
    have e := single_le_sum (s := univ) (fun j _ => le_min (hc j) hu) (mem_univ i)
    rwa [min_eq_right hi] at e
  · push Not at sat; simp_rw [fun i => min_eq_left (sat i).le]; exact min_le_left ..

/-- **Sharp relative advantage from splitting a claim.** Under constrained equal awards,
replace one nonnegative claim by $k≥1$ nonnegative claims of the same total; keep $m$
other claims and the estate unchanged. Let $P$ be the parent award and $Q$ the sum of the
new parts' awards. Then $P≤Q$ and $(m+k)Q≤k(m+1)P$. Any nonnegative cap attaining the
estate on each profile is allowed, even if not unique. The statement does not divide by
$P$ and therefore includes a zero original award.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, p. 199, defines constrained equal
allocations. The lower and upper bounds for replacing a claim by parts are proved here. -/
theorem split_bound {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] (c : I → ℝ) (d : J → ℝ)
    (hc : ∀ i, 0 ≤ c i) (u v : ℝ) (hu : 0 ≤ u) :
    let k := (Fintype.card I : ℝ); let m := (Fintype.card J : ℝ)
    let P := min (∑ i, c i) u; let Q := ∑ i, min (c i) v
    P + (∑ j, min (d j) u) = Q + (∑ j, min (d j) v) → P ≤ Q ∧ (m + k) * Q ≤ k * (m + 1) * P := by
  intro k m P Q budget
  have kp : 1 ≤ k := by
    dsimp [k]; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have mn : 0 ≤ m := by dsimp [m]; positivity
  have pn : 0 ≤ P := le_min (sum_nonneg fun i _ => hc i) hu
  have factor : m + k ≤ k * (m + 1) := by nlinarith [mul_nonneg mn (sub_nonneg.mpr kp)]
  have trivial (h : Q ≤ P) : (m + k) * Q ≤ k * (m + 1) * P :=
    (mul_le_mul_of_nonneg_left h (by linarith)).trans (mul_le_mul_of_nonneg_right factor pn)
  rcases le_total u v with le|le
  · have dd := sum_le_sum (s := univ) (fun j _ => min_le_min_left (d j) le)
    have cc := sum_le_sum (s := univ) (fun i _ => min_le_min_left (c i) le)
    exact ⟨(parts_ge c hc u hu).trans cc, trivial (by linarith)⟩
  · have dd := sum_le_sum (s := univ) (fun j _ => min_le_min_left (d j) le)
    refine ⟨by linarith, ?_⟩
    by_cases full : (∑ i, c i) ≤ u
    · apply trivial; change (∑ i, min (c i) v) ≤ min _ u; rw [min_eq_left full]
      exact sum_le_sum fun i _ => min_le_left ..
    · have pu : P=u := min_eq_right (le_of_not_ge full)
      have delta := sum_le_sum (s := univ) (fun j (_ : j ∈ univ) =>
        show min (d j) u - min (d j) v ≤ u - v by simp only [min_def]; split_ifs <;> linarith)
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at delta
      have qv := sum_le_sum (s := univ) (fun i (_ : i ∈ univ) => min_le_right (c i) v)
      rw [sum_const, card_univ, nsmul_eq_mul] at qv; change Q ≤ k * v at qv
      change _ ≤ m * (u - v) at delta; have gap : Q - P ≤ m * (u - v) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left gap (show 0 ≤ k by linarith),
        mul_le_mul_of_nonneg_left qv mn]

/-- **Attainment of the claim-splitting factor.** In a unit estate with $m$ outsider claims
of one and one parent claim of $k≥1$, the original common cap is $1/(m+1)$. Splitting the
parent into $k$ unit claims permits the common cap $1/(m+k)$. The resulting group award
is exactly $k(m+1)/(m+k)$ times the original award, including when there are no outsiders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, p. 199, gives the capped award rule.
The sharp family is proved here. -/
theorem sharp (k m : ℕ) (hk : 0 < k) : let u := 1 / ((m : ℝ) + 1); let v := 1 / ((m : ℝ) + k)
    let P := min (k : ℝ) u; let Q := (k : ℝ) * min 1 v
    P + m * min 1 u = 1 ∧ Q + m * min 1 v = 1 ∧ ((m : ℝ) + k) * Q = k * ((m : ℝ) + 1) * P := by
  intro u v P Q; have kp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have nn : (0 : ℝ) ≤ m := by positivity
  have d1 : 0 < (m : ℝ) + 1 := by linarith
  have d2 : 0 < (m : ℝ) + k := by linarith
  have h1 : u ≤ 1 := (div_le_one d1).2 (by linarith)
  have h2 : v ≤ 1 := (div_le_one d2).2 (by linarith)
  dsimp only [P, Q]; rw [min_eq_right (h1.trans kp), min_eq_right h1, min_eq_right h2]
  dsimp [u, v]; refine ⟨?_, ?_, ?_⟩ <;> field_simp [d1.ne', d2.ne'] <;> ring

end MathlibExt.GameTheory.CappedAwardSplitFactor
