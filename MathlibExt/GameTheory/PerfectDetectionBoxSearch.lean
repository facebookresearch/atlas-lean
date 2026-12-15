/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# The standard box-search game with perfect detection

The row player chooses the target box and maximizes elapsed time. The column player chooses a
permutation and minimizes it. A column lists boxes by inspection time, starting at index zero.
Rows and columns are pure actions of one matrix with known entries. Each player chooses the
weights on their own actions; there is no exogenous information about the target.

Source: Spyros Angelopoulos, Thomas Lidbetter and Konstantinos Panagiotou,
[*Search Games with Predictions*](https://arxiv.org/abs/2401.01149v2), v2, 4 September 2024,
§3.1, Theorem 1 and Lemma 2, pp. 5–6. Their standard-game solution is credited to Lidbetter
(2013), reference [47]. Only the standard game is treated here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PerfectDetectionBoxSearch

open Finset Convexity Matrix

variable {n : ℕ}

/-- **Time to detect a target.** The boxes are labelled by $0,\ldots,n$ and have known positive
inspection times $t_i$. A pure search action is any permutation $s$ listing the labels in
inspection order. For the target box $j$, add the times of precisely those boxes whose inspection
index is at most the index of $j$. Detection at $j$ is certain and its own time is charged.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, p. 5 (standard pure payoff). -/
noncomputable def elapsed (t : Fin (n + 1) → ℝ) (s : Equiv.Perm (Fin (n + 1)))
    (j : Fin (n + 1)) : ℝ := ∑ i, if s.symm i ≤ s.symm j then t i else 0

/-- **Guaranteed time in the standard search game.** For a nonempty list of known positive box
times, put $T=\sum_i t_i$. The candidate value in time units is $(T^2+\sum_i t_i^2)/(2T)$.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, Theorem 1, equation (1), p. 5. -/
noncomputable def value (t : Fin (n + 1) → ℝ) : ℝ :=
  ((∑ i, t i) ^ 2 + ∑ i, t i ^ 2) / (2 * ∑ i, t i)

private theorem sum_first (g : Fin (n + 1) → ℝ) :
    (∑ s : Equiv.Perm (Fin (n + 1)), g (s 0)) = n.factorial * ∑ f, g f := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp (fun s => g (s 0)), Fintype.sum_prod_type]
  simp [Fintype.card_perm, mul_sum]

/-- **Time-proportional hider.** On $n+1$ boxes with known positive real times, the hider chooses
box $j$ with probability $t_j/T$, where $T$ sums the times of all boxes.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, Lemma 2, p. 6. -/
noncomputable def hider (t : Fin (n + 1) → ℝ) (ht : ∀ i, 0 < t i) : StdSimplex ℝ (Fin (n + 1)) :=
  StdSimplex.ofWeights (fun i => t i / ∑ k, t k)
    (fun i => div_nonneg (ht i).le (sum_nonneg fun k _ => (ht k).le)) (by
      rw [← sum_div, div_self (sum_pos (fun k _ => ht k) univ_nonempty).ne'])

/-- **Time-proportional first box and uniform remaining order.** For $n+1$ boxes with positive
known times $t_i$ summing to $T$, assign to each permutation $s$ of the boxes the probability
$t_{s(0)}/(T n!)$. Thus the first box is time-proportional and all orders with that first box
are equally likely; for a single box the empty remainder has one ordering.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, Theorem 1, p. 5. The normalized permutation weights are proved here. -/
noncomputable def searcher (t : Fin (n + 1) → ℝ) (ht : ∀ i, 0 < t i) :
    StdSimplex ℝ (Equiv.Perm (Fin (n + 1))) :=
  StdSimplex.ofWeights (fun s => t (s 0) / ((∑ k, t k) * n.factorial))
    (fun s => div_nonneg (ht _).le (mul_nonneg (sum_nonneg fun k _ => (ht k).le) (by positivity)))
    (by
      have hT := sum_pos (fun k (_ : k ∈ univ) => ht k) univ_nonempty
      rw [← sum_div, sum_first, mul_comm, div_self (by positivity)])

private theorem weighted_time (t : Fin (n + 1) → ℝ) (s : Equiv.Perm (Fin (n + 1))) :
    2 * (∑ j, t j * elapsed t s j) = (∑ i, t i)^2 + ∑ i, t i ^ 2 := by
  let w (j i : Fin (n + 1)) := t j * (if s.symm i ≤ s.symm j then t i else 0)
  have pair (j i) : w j i + w i j = t j * t i + (if i = j then t j ^ 2 else 0) := by
    rcases lt_trichotomy (s.symm i) (s.symm j) with h | h | h
    · have hn : i ≠ j := fun he => h.ne (congrArg s.symm he)
      simp [w, h.le, h.not_ge, hn]
    · have he := s.symm.injective h
      subst i; simp [w]; ring
    · have hn : i ≠ j := fun he => h.ne (congrArg s.symm he.symm)
      simp [w, h.le, h.not_ge, hn, mul_comm]
  calc
    _ = 2 * (∑ j, ∑ i, w j i) := by simp [w, elapsed, mul_sum]
    _ = ∑ j, ∑ i, (w j i + w i j) := by
      simp only [sum_add_distrib, two_mul]
      congr 1; exact sum_comm
    _ = _ := by simp [pair, sum_add_distrib, ← mul_sum, ← sum_mul, pow_two]

/-- **The hider equalizes every inspection order.** Given positive known times on $n+1$ boxes,
pick target $j$ with probability $t_j/T$, where $T$ is total time. Against every fixed
permutation, the mean time through detection, including the target inspection, is
$(T^2+\sum_i t_i^2)/(2T)$.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, Lemma 2, p. 6. -/
theorem hider_equalizes (t : Fin (n + 1) → ℝ) (ht : ∀ i, 0 < t i)
    (s : Equiv.Perm (Fin (n + 1))) :
    (∑ j, (hider t ht).weights j * elapsed t s j) = value t := by
  change (∑ j, (t j / ∑ i, t i) * elapsed t s j) = _
  simp_rw [div_mul_eq_mul_div]; rw [← sum_div, value, ← weighted_time t s]
  have hT := sum_pos (fun i (_ : i ∈ univ) => ht i) univ_nonempty
  field_simp

private def reverseTail (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun k => k.rev.succ)
  invFun := Fin.cases 0 (fun k => k.rev.succ)
  left_inv := Fin.cases (by simp) (fun i => by simp)
  right_inv := Fin.cases (by simp) (fun i => by simp)

private theorem paired_term (s : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) (hj : j ≠ s 0)
    (u : ℝ) :
    (if s.symm i ≤ s.symm j then u else 0) +
      (if (s * reverseTail n).symm i ≤ (s * reverseTail n).symm j then u else 0) =
      u + (if i = s 0 then u else 0) + (if i = j then u else 0) := by
  generalize ha : s.symm i = a
  generalize hb : s.symm j = b
  have hi0 : i = s 0 ↔ a = 0 := ha ▸ s.symm_apply_eq.symm
  have hij : i = j ↔ a = b := by rw [← ha, ← hb, s.symm.injective.eq_iff]
  have hb0 : b ≠ 0 := fun h => hj (s.symm_apply_eq.mp (hb.trans h))
  change (if a ≤ b then u else 0) +
    (if (reverseTail n).symm (s.symm i) ≤ (reverseTail n).symm (s.symm j) then u else 0) = _
  rw [ha, hb]; simp only [hi0, hij]
  cases b using Fin.cases with
  | zero => contradiction
  | succ b =>
    cases a using Fin.cases with
    | zero => simp [reverseTail, Ne.symm (Fin.succ_ne_zero b)]
    | succ a =>
      simp only [reverseTail, Equiv.coe_fn_symm_mk, Fin.cases_succ, Fin.succ_le_succ_iff,
        Fin.rev_le_rev, Fin.succ_ne_zero, ite_false, add_zero, Fin.succ_inj]
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h.le, h.not_ge, h.ne]
      · simp
      · simp [h.le, h.not_ge, h.ne']

private theorem cost_first (t : Fin (n + 1) → ℝ) (s : Equiv.Perm (Fin (n + 1))) :
    elapsed t s (s 0) = t (s 0) := by
  unfold elapsed
  simp only [Equiv.symm_apply_apply, le_zero_iff, Equiv.symm_apply_eq]
  simp

private theorem paired_cost (t : Fin (n + 1) → ℝ) (s : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    elapsed t s j + elapsed t (s * reverseTail n) j =
      (∑ i, t i) + t (s 0) + t j - (if s 0 = j then ∑ i, t i else 0) := by
  by_cases hj : j = s 0
  · subst j
    have he : (s * reverseTail n) 0 = s 0 := rfl
    rw [cost_first, ← he, cost_first, he]; simp; ring
  · simp only [Ne.symm hj, ite_false, sub_zero, elapsed, ← sum_add_distrib]
    simp_rw [paired_term s _ j hj]; simp [sum_add_distrib]

private theorem weighted_permutations (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    2 * (∑ s : Equiv.Perm (Fin (n + 1)), t (s 0) * elapsed t s j) =
      n.factorial * ((∑ i, t i)^2 + ∑ i, t i ^ 2) := by
  let w (s : Equiv.Perm (Fin (n + 1))) := t (s 0) * elapsed t s j
  have perm := Equiv.sum_comp (Equiv.mulRight (reverseTail n)) w
  change (∑ s, w (s * reverseTail n)) = ∑ s, w s at perm
  have pair (s : Equiv.Perm (Fin (n + 1))) : w s + w (s * reverseTail n) =
      t (s 0) * ((∑ i, t i) + t (s 0) + t j - (if s 0 = j then ∑ i, t i else 0)) := by
    change t (s 0) * _ + t (s 0) * _ = _
    rw [← mul_add, paired_cost]
  change 2 * (∑ s, w s) = _
  calc
    _ = ∑ s, (w s + w (s * reverseTail n)) := by rw [sum_add_distrib, perm, two_mul]
    _ = _ := by
      simp_rw [pair]
      rw [sum_first (fun f => t f * ((∑ i, t i) + t f + t j - (if f = j then ∑ i, t i else 0)))]
      congr 1
      simp [mul_sub, mul_add, mul_ite, sum_sub_distrib, sum_add_distrib, ← sum_mul, pow_two]
      ring

/-- **The randomized search equalizes target boxes.** With $n+1$ positive known inspection
times summing to $T$, draw the first box proportionally to its time and choose a uniform order
of the rest. Every pure target has expected completion time $(T^2+\sum_i t_i^2)/(2T)$, including
its own inspection time.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, Theorem 1, p. 5. The target-by-target equality is proved here. -/
theorem searcher_equalizes (t : Fin (n + 1) → ℝ) (ht : ∀ i, 0 < t i) (j : Fin (n + 1)) :
    (∑ s, (searcher t ht).weights s * elapsed t s j) = value t := by
  change (∑ s : Equiv.Perm (Fin (n + 1)), (t (s 0) / ((∑ i, t i) * n.factorial)) * _) = _
  simp_rw [div_mul_eq_mul_div]; rw [← sum_div, value]
  have hT := sum_pos (fun i (_ : i ∈ univ) => ht i) univ_nonempty
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hw := weighted_permutations t j
  field_simp
  nlinarith only [hw]

/-- **Mixed payoff for perfect-detection search.** For $n+1$ boxes with known positive inspection
times, let $p$ be any distribution on target boxes and $q$ any distribution on full inspection
orders. The payoff is the expected time through completion of the target inspection when the target
and order are drawn independently from $p$ and $q$. The hider seeks to maximize this expectation and
the searcher seeks to minimize it.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, pp. 5–6, standard game. -/
noncomputable def payoff (t : Fin (n + 1) → ℝ) (p : StdSimplex ℝ (Fin (n + 1)))
    (q : StdSimplex ℝ (Equiv.Perm (Fin (n + 1)))) : ℝ :=
  p.weights ⬝ᵥ ((fun j s => elapsed t s j : Matrix _ _ ℝ) *ᵥ q.weights)

/-- **Value and saddle strategies for the standard box-search matrix.** There are $n+1$ boxes,
with known times $t_i>0$. The hider picks a box to maximize time, and the searcher picks a full
order to minimize it. The inspection that detects the target counts towards the payoff. Write
$T=\sum_i t_i$. The hider weights $t_j/T$ and the search law with time-proportional first box and
uniform remaining order yield $(T^2+\sum_i t_i^2)/(2T)$ against every opposing mixture. Hence
their pair is a saddle point of the complete-information game.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, Theorem 1 (equation (1)) and Lemma 2, pp. 5–6, citing Lidbetter (2013).
The mixed equalizer formulation for the indexed payoff matrix is proved here. -/
theorem saddle_value (t : Fin (n + 1) → ℝ) (ht : ∀ i, 0 < t i) :
    (∀ q, payoff t (hider t ht) q = value t) ∧ (∀ p, payoff t p (searcher t ht) = value t) := by
  constructor
  · intro q
    unfold payoff Matrix.mulVec dotProduct
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc, ← sum_mul, hider_equalizes, ← mul_sum, StdSimplex.total_of_fintype,
      mul_one]
  · intro p
    unfold payoff Matrix.mulVec dotProduct
    simp_rw [mul_comm (elapsed t _ _), searcher_equalizes, ← sum_mul, StdSimplex.total_of_fintype,
      one_mul]

private theorem mean_le {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) {f : ι → ℝ} {b : ℝ}
    (hb : ∀ i, f i ≤ b) : (∑ i, p.weights i * f i) ≤ b := by
  calc _ ≤ ∑ i, p.weights i * b := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hb i) (p.weights_nonneg i)
       _ = b := by rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]

private theorem bounds (t : Fin (n + 1) → ℝ) (ht : ∀ i, 0 < t i)
    (p : StdSimplex ℝ (Fin (n + 1))) (q : StdSimplex ℝ (Equiv.Perm (Fin (n + 1)))) :
    0 ≤ payoff t p q ∧ payoff t p q ≤ ∑ i, t i := by
  unfold payoff Matrix.mulVec dotProduct
  constructor
  · refine sum_nonneg fun i _ => mul_nonneg (p.weights_nonneg i) (sum_nonneg fun s _ => ?_)
    exact mul_nonneg (sum_nonneg fun k _ => by split <;> first | exact (ht k).le | exact le_rfl)
      (q.weights_nonneg s)
  · apply mean_le p
    intro j; simp_rw [mul_comm (elapsed t _ _)]
    exact mean_le q fun s => sum_le_sum fun k _ => by split <;> first | rfl | exact (ht k).le

/-- **Maximin and minimax expected detection time.** For $n+1$ boxes with positive known
inspection times $t_i$ and total $T$, use the zero-sum matrix of times through and including
the target. The hider maximizes over distributions on boxes and the searcher minimizes over
distributions on all inspection orders. Both orders of optimization give
$(T^2+\sum_i t_i^2)/(2T)$; the hider uses weights $t_i/T$, and the searcher chooses its first
box with these weights and uniformly orders the rest.

Source: Angelopoulos, Lidbetter and Panagiotou, [arXiv:2401.01149v2](https://arxiv.org/abs/2401.01149v2),
4 September 2024, §3.1, Theorem 1 and Lemma 2, pp. 5–6, for the standard game. -/
theorem minimax_value (t : Fin (n + 1) → ℝ) (ht : ∀ i, 0 < t i) :
    (⨆ p, ⨅ q, payoff t p q) = value t ∧ (⨅ q, ⨆ p, payoff t p q) = value t := by
  let : Nonempty (StdSimplex ℝ (Fin (n + 1))) := ⟨hider t ht⟩
  let : Nonempty (StdSimplex ℝ (Equiv.Perm (Fin (n + 1)))) := ⟨searcher t ht⟩
  obtain ⟨hh, hs⟩ := saddle_value t ht
  have hle (p) : (⨅ q, payoff t p q) ≤ value t := by
    rw [← hs p]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun q => (bounds t ht p q).1⟩ _
  have hge (q) : value t ≤ ⨆ p, payoff t p q := by
    rw [← hh q]
    exact le_ciSup ⟨_, Set.forall_mem_range.mpr fun p => (bounds t ht p q).2⟩ _
  constructor
  · refine le_antisymm (ciSup_le hle) ?_
    have h := le_ciSup (f := fun p => ⨅ q, payoff t p q)
      ⟨_, Set.forall_mem_range.mpr hle⟩ (hider t ht)
    simpa only [hh, ciInf_const] using h
  · refine le_antisymm ?_ (le_ciInf hge)
    have h := ciInf_le (f := fun q => ⨆ p, payoff t p q)
      ⟨_, Set.forall_mem_range.mpr hge⟩ (searcher t ht)
    simpa only [hs, ciSup_const] using h

end MathlibExt.GameTheory.PerfectDetectionBoxSearch
