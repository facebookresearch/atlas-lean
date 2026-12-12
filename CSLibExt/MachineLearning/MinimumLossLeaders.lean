/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Following a minimum-loss expert under binary losses

The set of leaders need not shrink over the whole run: experts can return when the minimum loss
increases. Counting the active ties controls both pure and uniform choices among current leaders.
-/

@[expose] public section

namespace Cslib.MachineLearning.MinimumLossLeaders

open Finset Real

variable {n : ℕ} [NeZero n]

private def score (b : ℕ → Fin n → Bool) (t : ℕ) (i : Fin n) :=
  ∑ u ∈ range t, if b u i then 1 else 0

/-- **Least cumulative binary loss before a round.**
For a nonempty finite collection of experts, sum the binary losses incurred by each expert in the
first $t$ rounds and take the least of those totals. At time zero all totals are zero.

Source: Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, pp. 9–10 of the author-hosted chapter, uses the least
cumulative action loss for its binary greedy algorithms. The zero-based indexing is defined here. -/
def best (b : ℕ → Fin n → Bool) (t : ℕ) : ℕ :=
  univ.inf' univ_nonempty (fun i => ∑ u ∈ range t, if b u i then 1 else 0)

/-- **Experts tied at the current minimum.**
With positive finite expert count, an expert is a leader before round $t$ if its cumulative
binary loss in rounds $0,\ldots,t-1$ equals the smallest such loss. The round-$t$ outcome
is not used in selecting this set, which initially contains every expert.

Source: Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, pp. 9–10 of the author-hosted chapter, defines the
minimum-loss actions for greedy and randomized greedy. The finite-set encoding is used here. -/
def leaders (b : ℕ → Fin n → Bool) (t : ℕ) :=
  univ.filter fun i => (∑ u ∈ range t, if b u i then 1 else 0) = best b t

private theorem best_le (b : ℕ → Fin n → Bool) (t : ℕ) (i : Fin n) : best b t ≤ score b t i :=
  inf'_le _ (mem_univ i)

private theorem mem_leaders {b : ℕ → Fin n → Bool} {t : ℕ} {i : Fin n} :
    i ∈ leaders b t ↔ score b t i = best b t := by simp [leaders, score]

private theorem inhabited (b : ℕ → Fin n → Bool) (t : ℕ) : (leaders b t).Nonempty := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin n)) (score b t)
  exact ⟨i, mem_leaders.mpr hi.symm⟩

/-- **Binary leaders agree with the full-information expert comparator.**
For positive finite expert count, view loss bits as the real numbers zero and one. Then the
least integer score before any round equals the real best fixed loss in the full-information
model. Its set of minimizing actions is precisely the finite set used by the greedy algorithms.

Source: Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, pp. 9–10 of the author-hosted chapter, uses binary
loss and the action set minimizing its cumulative sum. The agreement between the finite-set
integer representation and the real-valued policy interface is proved here. -/
theorem agrees_with_onlineExperts (b : ℕ → Fin n → Bool) (t : ℕ) :
    let v := fun u i => if b u i then (1 : Set.Icc (0 : ℝ) 1) else 0
    (best b t : ℝ) = OnlineExperts.bestLoss v t ∧
      (↑(leaders b t) : Set (Fin n)) = OnlineExperts.leaders v t := by
  let v := fun u i => if b u i then (1 : Set.Icc (0 : ℝ) 1) else 0
  have cum (i : Fin n) : MathlibExt.GameTheory.Regret.cumulativeLoss
      (fun (u : Fin t) j => (v u.val j : ℝ)) i = score b t i := by
    rw [MathlibExt.GameTheory.Regret.cumulativeLoss,
      Fin.sum_univ_eq_sum_range (fun u => (v u i : ℝ)) t, score, Nat.cast_sum]
    apply sum_congr rfl; intro u _; cases e : b u i <;> simp [e, v]
  have m : (best b t : ℝ) = OnlineExperts.bestLoss v t := by
    apply le_antisymm
    · apply le_inf'; intro i _; rw [cum]; exact_mod_cast best_le b t i
    · obtain ⟨i, hi⟩ := inhabited b t
      apply (inf'_le (MathlibExt.GameTheory.Regret.cumulativeLoss
        (fun (u : Fin t) j => (v u.val j : ℝ))) (mem_univ i)).trans
      rw [cum, mem_leaders.mp hi]
  refine ⟨m, ?_⟩; ext i
  change i ∈ leaders b t ↔
    MathlibExt.GameTheory.Regret.cumulativeLoss _ i = OnlineExperts.bestLoss v t
  rw [mem_leaders, cum, ← m]; exact_mod_cast Iff.rfl

private theorem start (b : ℕ → Fin n → Bool) : best b 0 = 0 ∧ leaders b 0 = univ := by
  have z : best b 0 = 0 := by simpa [score] using best_le b 0 0
  exact ⟨z, by simp [leaders, z]⟩

omit [NeZero n] in
private theorem step_score (b : ℕ → Fin n → Bool) (t : ℕ) (i : Fin n) :
    score b (t + 1) i = score b t i + if b t i then 1 else 0 := sum_range_succ ..

private theorem step_best (b : ℕ → Fin n → Bool) (t : ℕ) :
    best b t ≤ best b (t + 1) ∧ best b (t + 1) ≤ best b t + 1 := by
  constructor
  · apply le_inf'; intro i _; change _ ≤ score b (t + 1) i; rw [step_score]
    exact (best_le b t i).trans (Nat.le_add_right ..)
  · obtain ⟨i, hi⟩ := inhabited b t
    have h := best_le b (t + 1) i; rw [step_score, mem_leaders.mp hi] at h
    split at h <;> omega

private def losing (b : ℕ → Fin n → Bool) (t : ℕ) := (leaders b t).filter fun i => b t i = true

private theorem same {b : ℕ → Fin n → Bool} {t : ℕ} (eq : best b (t + 1) = best b t) :
    leaders b (t + 1) = leaders b t \ losing b t := by
  ext i; simp only [mem_leaders, mem_sdiff, losing, mem_filter, step_score, eq]
  have h := best_le b t i; cases b t i <;> simp; omega

private theorem harmonic_charge (m k : ℕ) (hm : 0 < m) :
    (k : ℝ) / (m + k) + (harmonic m : ℝ) ≤ harmonic (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos : 0 < (m : ℝ) + k := by positivity
    have h := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ k) pos
      (show (m : ℝ) + k ≤ m + (k + 1) by linarith)
    rw [← Nat.add_assoc, harmonic_succ]; push_cast
    rw [add_div]; simp only [one_div] at *
    have eq : (m : ℝ) + (k + 1) = m + k + 1 := by ring
    calc
      _ = ((k : ℝ) / (m + (k + 1)) + harmonic m) + ((m : ℝ) + k + 1)⁻¹ := by rw [eq]; ring
      _ ≤ _ := add_le_add ((add_le_add h (le_refl _)).trans ih) le_rfl

private theorem harm_mono {m k : ℕ} (h : m ≤ k) : harmonic m ≤ harmonic k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, harmonic_succ]
    exact le_add_of_le_of_nonneg (ih (by omega)) (by positivity)

/-- **Greedy loss with deterministic leader selection.**
For $n>0$ experts with binary round losses, choose any current minimum-loss expert before each
round. Up to horizon $T$, the total loss incurred is at most $n$ times the best fixed expert's
loss plus $n-1$. In fact the additive term can be replaced by $n$ minus the number of experts
tied at the minimum after the last round. This includes the rule choosing the least tied index.

Source: Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.2 and its proof, pp. 9–10 of the
author-hosted chapter, give the bound and leader-count invariant for the least-index tie rule.
Here the inequality for every selection from the tied set, including $T=0$, is proved. -/
theorem greedy_bound (b : ℕ → Fin n → Bool) (pick : ℕ → Fin n)
    (hp : ∀ t, pick t ∈ leaders b t) (T : ℕ) :
    (∑ t ∈ range T, if b t (pick t) then 1 else 0) + (leaders b T).card ≤ n * best b T + n ∧
      (∑ t ∈ range T, if b t (pick t) then 1 else 0) ≤ n * best b T + (n - 1) := by
  have inv (t) : (∑ u ∈ range t, if b u (pick u) then 1 else 0) + (leaders b t).card ≤
      n * best b t + n := by
    induction t with
    | zero => simp [(start b).1, (start b).2]
    | succ t ih =>
      rw [sum_range_succ]; by_cases h : best b (t + 1) = best b t
      · have sc := card_sdiff_add_card_eq_card (s := losing b t) (t := leaders b t)
          (filter_subset _ _)
        rw [same h, h]; by_cases wrong : b t (pick t) = true
        · have nz : 0 < (losing b t).card := card_pos.mpr ⟨pick t, mem_filter.mpr ⟨hp t, wrong⟩⟩
          simp only [wrong, ↓reduceIte]; omega
        · rw [ite_eq_right wrong]; omega
      · have inc := step_best b t; have e : best b (t + 1) = best b t + 1 := by omega
        have cap : (leaders b (t + 1)).card ≤ n := by simpa using card_le_univ (leaders b (t + 1))
        have pre := card_pos.mpr (inhabited b t); rw [e, Nat.mul_add]; split <;> omega
  have h := inv T; have nz := card_pos.mpr (inhabited b T); exact ⟨h, by omega⟩

/-- **Loss of uniform random tie-breaking among current leaders.**
For $n>0$ experts with binary losses, predict each round by sampling uniformly from those at
the least cumulative loss. The expected total loss over any fixed finite sequence is at most
$H_n L_* + H_n-1$, where $H_n$ is the $n$th harmonic number and $L_*$ is the best expert's
total loss on the whole sequence. Consequently it is at most $(1+\ln n)L_*+\ln n$.
The leaders are recomputed after every round, including rounds on which they all lose.

Source: Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.4, pp. 10–11 of the author-hosted chapter,
states the natural-logarithm inequality for binary losses. Its proof charges fractions of
lost leaders to a harmonic sum; the explicit $H_n$ coefficient for all completed levels of
the minimum and the zero-horizon formulation are proved here. -/
theorem uniform_bound (b : ℕ → Fin n → Bool) (T : ℕ) :
    let R := ∑ t ∈ range T, (((leaders b t).filter (fun i => b t i = true)).card : ℝ) /
      (leaders b t).card
    R ≤ (harmonic n : ℝ) * best b T + harmonic n - 1 ∧
      R ≤ (1 + log n) * best b T + log n := by
  let cost := fun t => ((losing b t).card : ℝ) / (leaders b t).card
  have inv (t) : (∑ u ∈ range t, cost u) + (harmonic (leaders b t).card : ℝ) ≤
      (harmonic n : ℝ) * best b t + harmonic n := by
    induction t with
    | zero => simp [(start b).1, (start b).2]
    | succ t ih =>
      rw [sum_range_succ]; by_cases eq : best b (t + 1) = best b t
      · have cc := card_sdiff_add_card_eq_card (s := losing b t) (t := leaders b t)
          (filter_subset _ _)
        rw [← same eq] at cc
        have charge := harmonic_charge _ (losing b t).card (card_pos.mpr (inhabited b (t + 1)))
        have cr : ((leaders b (t + 1)).card : ℝ) + (losing b t).card = (leaders b t).card := by
          exact_mod_cast cc
        rw [cc, cr] at charge; change (∑ u ∈ range t, cost u) + _ + _ ≤ _; rw [eq]
        change ((losing b t).card : ℝ) / (leaders b t).card + _ ≤ _ at charge
        dsimp only [cost] at *; linarith
      · have inc := step_best b t; have e : best b (t + 1) = best b t + 1 := by omega
        have cap : (leaders b (t + 1)).card ≤ n := by simpa using card_le_univ (leaders b (t + 1))
        have hcap : (harmonic (leaders b (t + 1)).card : ℝ) ≤ harmonic n := by
          exact_mod_cast harm_mono cap
        have hl : 1 ≤ (harmonic (leaders b t).card : ℝ) := by
          have hh := harm_mono (card_pos.mpr (inhabited b t))
          norm_num [harmonic_succ] at hh; exact_mod_cast hh
        have cost1 : cost t ≤ 1 := by
          apply (div_le_one (by exact_mod_cast card_pos.mpr (inhabited b t))).mpr
          exact_mod_cast card_le_card (filter_subset _ _ : losing b t ⊆ leaders b t)
        rw [e, Nat.cast_add, Nat.cast_one, mul_add]; linarith
  have hl : 1 ≤ (harmonic (leaders b T).card : ℝ) := by
    have h := harm_mono (card_pos.mpr (inhabited b T))
    norm_num [harmonic_succ] at h; exact_mod_cast h
  have endb := inv T; have q := harmonic_le_one_add_log n
  change (∑ t ∈ range T, cost t) ≤ _ ∧ (∑ t ∈ range T, cost t) ≤ _
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right q (show (0 : ℝ) ≤ best b T by positivity)]

end Cslib.MachineLearning.MinimumLossLeaders
