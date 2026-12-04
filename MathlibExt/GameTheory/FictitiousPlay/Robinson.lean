/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FictitiousPlay.RobinsonPlay
public import MathlibExt.GameTheory.ZeroSumBestResponse
public import MathlibExt.GameTheory.ZeroSumLP
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robinson's theorem: fictitious play solves finite zero-sum games

Let `A : Matrix (Fin m) (Fin n) ℝ` be a finite matrix game, row player maximizing, with the
conventions of `MathlibExt.GameTheory.ZeroSumMinimax`. Let `(U, V, r, c)` be a Robinson vector
system (`IsRobinsonPlay`): `r t` maximizes the row scores `V t`, `c t` minimizes the column scores
`U t`, ties are broken arbitrarily, and `U (t + 1) = U t + A (r t)`, `V (t + 1) = V t + A ⬝ (c t)`
simultaneously. If the initial bracket is closed, `min U 0 = max V 0`, then

* the normalized bracket gap `(max V t - min U t) / t` tends to `0`
  (`IsRobinsonPlay.tendsto_gap_div`), and
* both `min U t / t` and `max V t / t` tend to the value of the game
  (`IsRobinsonPlay.tendsto_inf'_div`, `IsRobinsonPlay.tendsto_sup'_div`, combined in
  `IsRobinsonPlay.robinson`).

Shifting the row scores by a constant does not change the play, so the same conclusions hold for
arbitrary initial scores (`IsRobinsonPlay.tendsto_gap_div_of_any`,
`IsRobinsonPlay.robinson_of_any`).

The value is `matrixGameValue A`, the maximin value over mixed strategies; by von Neumann's
minimax theorem `matrixGame_minimax` it is also the minimax value
(`matrixGameValue_eq_iInf_iSup`). Neither the gap nor the limit is assumed: the upper bound on the
gap is Robinson's Lemma 4 (`IsRobinsonPlay.eventually_gap_le`), and the matching lower bounds come
from a saddle point (`matrixGame_exists_isSaddlePointOn`), whose payoff is identified with the
value in `matrixGameValue_eq_of_isSaddle`.

The selected actions themselves need not converge; see the tests for a constant game in which
the last played row alternates forever.

Source: J. Robinson, *An iterative method of solving a game*, Ann. of Math. (2) 54 (1951),
296–301, Theorem on p. 297.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FictitiousPlay

open Finset Filter Topology Matrix Convexity

open MathlibExt.GameTheory.ZeroSumLP (matrixGameValue)

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

/-- By von Neumann's minimax theorem, the value is also the minimax payoff. -/
theorem matrixGameValue_eq_iInf_iSup (hm : 0 < m) (hn : 0 < n) :
    matrixGameValue A =
      ⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q.weights) :=
  matrixGame_minimax hm hn A

/-- The payoff of a saddle point is the value of the game. -/
theorem matrixGameValue_eq_of_isSaddle {p₀ : StdSimplex ℝ (Fin m)} {q₀ : StdSimplex ℝ (Fin n)}
    (hp : ∀ p : StdSimplex ℝ (Fin m),
      p.weights ⬝ᵥ (A *ᵥ q₀.weights) ≤ p₀.weights ⬝ᵥ (A *ᵥ q₀.weights))
    (hq : ∀ q : StdSimplex ℝ (Fin n),
      p₀.weights ⬝ᵥ (A *ᵥ q₀.weights) ≤ p₀.weights ⬝ᵥ (A *ᵥ q.weights)) :
    matrixGameValue A = p₀.weights ⬝ᵥ (A *ᵥ q₀.weights) := by
  have : Nonempty (StdSimplex ℝ (Fin m)) := ⟨p₀⟩
  have : Nonempty (StdSimplex ℝ (Fin n)) := ⟨q₀⟩
  have hbdd (p : StdSimplex ℝ (Fin m)) : BddBelow (Set.range fun q : StdSimplex ℝ (Fin n) =>
      p.weights ⬝ᵥ (A *ᵥ q.weights)) := by
    apply (isCompact_range ?_).bddBelow
    have hc : Continuous fun q : Fin n → ℝ => p.weights ⬝ᵥ (A *ᵥ q) := by
      simp only [dotProduct, mulVec]; fun_prop
    exact hc.comp (continuous_pi fun i => StdSimplex.continuous_weights_apply ℝ i)
  have hinf (p : StdSimplex ℝ (Fin m)) :
      ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights) ≤
        p₀.weights ⬝ᵥ (A *ᵥ q₀.weights) :=
    (ciInf_le (hbdd p) q₀).trans (hp p)
  exact le_antisymm (ciSup_le hinf)
    (le_ciSup_of_le ⟨_, Set.forall_mem_range.2 hinf⟩ p₀ (le_ciInf hq))

namespace IsRobinsonPlay

variable {U : ℕ → Fin n → ℝ} {V : ℕ → Fin m → ℝ} {r : ℕ → Fin m} {c : ℕ → Fin n}

/-- The minimal column score is at most any weighted average of the column scores. -/
theorem le_weighted_U (h : IsRobinsonPlay A U V r c) (q : StdSimplex ℝ (Fin n)) (t : ℕ) :
    U t (c t) ≤ ∑ j, q.weights j * U t j :=
  calc U t (c t) = ∑ j, q.weights j * U t (c t) := by
        rw [← sum_mul, q.total_of_fintype, one_mul]
    _ ≤ ∑ j, q.weights j * U t j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h.col_best t j) (q.weights_nonneg j)

/-- The maximal row score is at least any weighted average of the row scores. -/
theorem weighted_V_le (h : IsRobinsonPlay A U V r c) (p : StdSimplex ℝ (Fin m)) (t : ℕ) :
    ∑ i, p.weights i * V t i ≤ V t (r t) :=
  calc ∑ i, p.weights i * V t i ≤ ∑ i, p.weights i * V t (r t) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.row_best t i) (p.weights_nonneg i)
    _ = V t (r t) := by rw [← sum_mul, p.total_of_fintype, one_mul]

theorem weighted_U_eq (h : IsRobinsonPlay A U V r c) (q : StdSimplex ℝ (Fin n)) (t : ℕ) :
    ∑ j, q.weights j * U t j =
      ∑ j, q.weights j * U 0 j + ∑ u ∈ range t, (A *ᵥ q.weights) (r u) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    simp only [h.U_succ, mul_add, sum_add_distrib, mulVec, dotProduct]
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _

theorem weighted_V_eq (h : IsRobinsonPlay A U V r c) (p : StdSimplex ℝ (Fin m)) (t : ℕ) :
    ∑ i, p.weights i * V t i =
      ∑ i, p.weights i * V 0 i + ∑ u ∈ range t, ∑ i, p.weights i * A i (c u) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    simp only [h.V_succ, mul_add, sum_add_distrib]

/-- Saddle-point bounds: `min U t ≤ C₁ + t v` and `C₂ + t v ≤ max V t`, where `v` is the value
and the constants depend only on the initial scores and a saddle point. -/
theorem exists_saddle_bounds (h : IsRobinsonPlay A U V r c) :
    ∃ C₁ C₂ : ℝ, ∀ t : ℕ, U t (c t) ≤ C₁ + t * matrixGameValue A ∧
      C₂ + t * matrixGameValue A ≤ V t (r t) := by
  classical
  obtain ⟨p₀, q₀, hp, hq⟩ :=
    matrixGame_exists_isSaddlePointOn (Fin.pos (r 0)) (Fin.pos (c 0)) A
  rw [matrixGameValue_eq_of_isSaddle hp hq]
  set v := p₀.weights ⬝ᵥ (A *ᵥ q₀.weights)
  have hrow (i : Fin m) : (A *ᵥ q₀.weights) i ≤ v := by
    have := hp (StdSimplex.single i)
    rwa [ZeroSumBestResponse.single_weights_dotProduct] at this
  have hcol (j : Fin n) : v ≤ ∑ i, p₀.weights i * A i j := by
    have := hq (StdSimplex.single j)
    simpa [StdSimplex.single, Finsupp.single_eq_pi_single, mulVec_single_one, dotProduct]
      using this
  refine ⟨∑ j, q₀.weights j * U 0 j, ∑ i, p₀.weights i * V 0 i, fun t => ⟨?_, ?_⟩⟩
  · have hs : ∑ u ∈ range t, (A *ᵥ q₀.weights) (r u) ≤ ∑ u ∈ range t, v :=
      sum_le_sum fun u _ => hrow (r u)
    rw [sum_const, card_range, nsmul_eq_mul] at hs
    linarith [h.le_weighted_U q₀ t, h.weighted_U_eq q₀ t]
  · have hs : ∑ u ∈ range t, v ≤ ∑ u ∈ range t, ∑ i, p₀.weights i * A i (c u) :=
      sum_le_sum fun u _ => hcol (c u)
    rw [sum_const, card_range, nsmul_eq_mul] at hs
    linarith [h.weighted_V_le p₀ t, h.weighted_V_eq p₀ t]

/-- **Robinson's theorem, gap form.** With a closed initial bracket, the normalized bracket gap
`(max V t - min U t) / t` tends to zero. -/
theorem tendsto_gap_div (h : IsRobinsonPlay A U V r c) (h0 : U 0 (c 0) = V 0 (r 0)) :
    Tendsto (fun t : ℕ => (V t (r t) - U t (c t)) / t) atTop (𝓝 0) := by
  obtain ⟨C₁, C₂, hC⟩ := h.exists_saddle_bounds
  have hlow (t : ℕ) : C₂ - C₁ ≤ V t (r t) - U t (c t) := by
    linarith [(hC t).1, (hC t).2]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hlim := tendsto_const_div_atTop_nhds_zero_nat (C₂ - C₁)
    filter_upwards [hlim.eventually (eventually_gt_nhds ha)] with t ht
    exact ht.trans_le (div_le_div_of_nonneg_right (hlow t) (Nat.cast_nonneg t))
  · filter_upwards [h.eventually_gap_le h0.ge (half_pos hb), eventually_gt_atTop 0]
      with t h₁ h₂
    have htpos : (0 : ℝ) < t := by exact_mod_cast h₂
    rw [div_lt_iff₀ htpos]
    nlinarith

/-- Shifting all row scores by a constant gives another vector system with the same actions. -/
theorem sub_V (h : IsRobinsonPlay A U V r c) (g : ℝ) :
    IsRobinsonPlay A U (fun t i => V t i - g) r c where
  row_best t i := by simpa using h.row_best t i
  col_best := h.col_best
  U_succ := h.U_succ
  V_succ t i := by simp only [h.V_succ t i]; ring

/-- The normalized gap tends to zero for arbitrary initial scores: shifting the row scores by the
initial gap closes the bracket without changing the play. (Robinson assumes a closed bracket.) -/
theorem tendsto_gap_div_of_any (h : IsRobinsonPlay A U V r c) :
    Tendsto (fun t : ℕ => (V t (r t) - U t (c t)) / t) atTop (𝓝 0) := by
  set g := V 0 (r 0) - U 0 (c 0)
  have hs := (h.sub_V g).tendsto_gap_div (by simp [g])
  have hg := tendsto_const_div_atTop_nhds_zero_nat g
  convert hs.add hg using 1
  · funext t
    rw [← add_div]
    ring_nf
  · simp

/-- **Robinson's theorem, lower estimate.** If the normalized gap tends to zero, then
`min U t / t` tends to the value of the game. -/
theorem tendsto_min_div_of_tendsto_gap (h : IsRobinsonPlay A U V r c)
    (hgap : Tendsto (fun t : ℕ => (V t (r t) - U t (c t)) / t) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => U t (c t) / t) atTop (𝓝 (matrixGameValue A)) := by
  obtain ⟨C₁, C₂, hC⟩ := h.exists_saddle_bounds
  set v := matrixGameValue A
  have hup : Tendsto (fun t : ℕ => v + C₁ / t) atTop (𝓝 v) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C₁)
  have hlo : Tendsto (fun t : ℕ => v + C₂ / t - (V t (r t) - U t (c t)) / t) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C₂)).sub
      hgap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    rw [le_div_iff₀ htpos, sub_mul, add_mul, div_mul_cancel₀ _ htpos.ne',
      div_mul_cancel₀ _ htpos.ne']
    linarith [(hC t).2]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    rw [div_le_iff₀ htpos, add_mul, div_mul_cancel₀ _ htpos.ne']
    linarith [(hC t).1]

/-- **Robinson's theorem, upper estimate.** If the normalized gap tends to zero, then
`max V t / t` tends to the value of the game. -/
theorem tendsto_max_div_of_tendsto_gap (h : IsRobinsonPlay A U V r c)
    (hgap : Tendsto (fun t : ℕ => (V t (r t) - U t (c t)) / t) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => V t (r t) / t) atTop (𝓝 (matrixGameValue A)) := by
  obtain ⟨C₁, C₂, hC⟩ := h.exists_saddle_bounds
  set v := matrixGameValue A
  have hlo : Tendsto (fun t : ℕ => v + C₂ / t) atTop (𝓝 v) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C₂)
  have hup : Tendsto (fun t : ℕ => v + C₁ / t + (V t (r t) - U t (c t)) / t) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C₁)).add
      hgap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    rw [le_div_iff₀ htpos, add_mul, div_mul_cancel₀ _ htpos.ne']
    linarith [(hC t).2]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    rw [div_le_iff₀ htpos, add_mul, add_mul, div_mul_cancel₀ _ htpos.ne',
      div_mul_cancel₀ _ htpos.ne']
    linarith [(hC t).1]

/-- **Robinson's theorem, lower estimate.** With a closed initial bracket, `min U t / t` tends to
the value of the game. -/
theorem tendsto_min_div (h : IsRobinsonPlay A U V r c) (h0 : U 0 (c 0) = V 0 (r 0)) :
    Tendsto (fun t : ℕ => U t (c t) / t) atTop (𝓝 (matrixGameValue A)) :=
  h.tendsto_min_div_of_tendsto_gap (h.tendsto_gap_div h0)

/-- **Robinson's theorem, upper estimate.** With a closed initial bracket, `max V t / t` tends to
the value of the game. -/
theorem tendsto_max_div (h : IsRobinsonPlay A U V r c) (h0 : U 0 (c 0) = V 0 (r 0)) :
    Tendsto (fun t : ℕ => V t (r t) / t) atTop (𝓝 (matrixGameValue A)) :=
  h.tendsto_max_div_of_tendsto_gap (h.tendsto_gap_div h0)

theorem inf'_eq (h : IsRobinsonPlay A U V r c) (t : ℕ) :
    univ.inf' ⟨c 0, mem_univ _⟩ (U t) = U t (c t) :=
  le_antisymm (inf'_le _ (mem_univ _)) (le_inf' _ _ fun j _ => h.col_best t j)

theorem sup'_eq (h : IsRobinsonPlay A U V r c) (t : ℕ) :
    univ.sup' ⟨r 0, mem_univ _⟩ (V t) = V t (r t) :=
  le_antisymm (sup'_le _ _ fun i _ => h.row_best t i) (le_sup' _ (mem_univ _))

/-- **Robinson's theorem** with explicit extrema: `(max V t - min U t) / t → 0`. -/
theorem tendsto_sup'_sub_inf'_div (h : IsRobinsonPlay A U V r c)
    (h0 : univ.inf' ⟨c 0, mem_univ _⟩ (U 0) = univ.sup' ⟨r 0, mem_univ _⟩ (V 0)) :
    Tendsto (fun t : ℕ =>
      (univ.sup' ⟨r 0, mem_univ _⟩ (V t) - univ.inf' ⟨c 0, mem_univ _⟩ (U t)) / t)
      atTop (𝓝 0) := by
  simp only [h.inf'_eq, h.sup'_eq] at h0 ⊢
  exact h.tendsto_gap_div h0

/-- **Robinson's theorem** with explicit extrema: `min U t / t` tends to the value. -/
theorem tendsto_inf'_div (h : IsRobinsonPlay A U V r c)
    (h0 : univ.inf' ⟨c 0, mem_univ _⟩ (U 0) = univ.sup' ⟨r 0, mem_univ _⟩ (V 0)) :
    Tendsto (fun t : ℕ => univ.inf' ⟨c 0, mem_univ _⟩ (U t) / t) atTop
      (𝓝 (matrixGameValue A)) := by
  simp only [h.inf'_eq, h.sup'_eq] at h0 ⊢
  exact h.tendsto_min_div h0

/-- **Robinson's theorem** with explicit extrema: `max V t / t` tends to the value. -/
theorem tendsto_sup'_div (h : IsRobinsonPlay A U V r c)
    (h0 : univ.inf' ⟨c 0, mem_univ _⟩ (U 0) = univ.sup' ⟨r 0, mem_univ _⟩ (V 0)) :
    Tendsto (fun t : ℕ => univ.sup' ⟨r 0, mem_univ _⟩ (V t) / t) atTop
      (𝓝 (matrixGameValue A)) := by
  simp only [h.inf'_eq, h.sup'_eq] at h0 ⊢
  exact h.tendsto_max_div h0

/-- **Robinson's theorem (1951).** For a finite real matrix game and any Robinson vector system
(simultaneous fictitious play, arbitrary tie-breaking) whose initial scores satisfy
`min U 0 = max V 0`, both `min U t / t` and `max V t / t` converge to the value of the game. -/
theorem robinson (h : IsRobinsonPlay A U V r c)
    (h0 : univ.inf' ⟨c 0, mem_univ _⟩ (U 0) = univ.sup' ⟨r 0, mem_univ _⟩ (V 0)) :
    Tendsto (fun t : ℕ => univ.inf' ⟨c 0, mem_univ _⟩ (U t) / t) atTop
        (𝓝 (matrixGameValue A)) ∧
      Tendsto (fun t : ℕ => univ.sup' ⟨r 0, mem_univ _⟩ (V t) / t) atTop
        (𝓝 (matrixGameValue A)) :=
  ⟨h.tendsto_inf'_div h0, h.tendsto_sup'_div h0⟩

/-- Robinson's conclusion without the closed-bracket normalization: for arbitrary initial
score vectors, `min U t / t` and `max V t / t` both converge to the value of the game. -/
theorem robinson_of_any (h : IsRobinsonPlay A U V r c) :
    Tendsto (fun t : ℕ => univ.inf' ⟨c 0, mem_univ _⟩ (U t) / t) atTop
        (𝓝 (matrixGameValue A)) ∧
      Tendsto (fun t : ℕ => univ.sup' ⟨r 0, mem_univ _⟩ (V t) / t) atTop
        (𝓝 (matrixGameValue A)) := by
  simp only [h.inf'_eq, h.sup'_eq]
  exact ⟨h.tendsto_min_div_of_tendsto_gap h.tendsto_gap_div_of_any,
    h.tendsto_max_div_of_tendsto_gap h.tendsto_gap_div_of_any⟩

end IsRobinsonPlay

end MathlibExt.GameTheory.FictitiousPlay

end
