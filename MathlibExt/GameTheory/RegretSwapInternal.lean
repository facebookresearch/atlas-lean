/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.RegretModificationRules
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Swap, internal and external regret compared

Let `K` be a finite type of `N` actions, `play t : K → ℝ` the weights played in round `t` and
`loss t : K → ℝ` the losses. Swap regret (`swapRegret`) is the gain of the best map `δ : K → K`
applied to the played actions, and internal regret (`internalRegret`) that of the best map moving
a single action. Every map `δ` gains, on each action `a`, at most what the switch from `a` to
`δ a` gains, so swap regret is at most `N` times internal regret; uniform play against a loss
vector that is `0` on one action and `1` on the others shows that the factor `N - 1` is attained.
In the other direction, swap regret is not bounded in terms of external regret
(`externalRegret`): on three actions, deterministic play with binary losses can have external
regret `0` and swap regret `3m` over `6m` rounds.

## Main results

* `swapRegret_le_card_mul_internalRegret`: swap regret is at most `N` times internal regret.
* `internalRegret_eq_one_swapRegret_eq_of_uniform`: for `N ≥ 2` actions, uniform play over `N`
  rounds against a loss vector that is `0` on one action and `1` on the others has internal
  regret `1` and swap regret `N - 1`.
* `exists_externalRegret_eq_zero_swapRegret_eq`: on three actions, external regret `0` and swap
  regret `3m` over `6m` rounds.
* `exists_externalRegret_pos_lt_swapRegret_div`: on three actions, the ratio of swap to external
  regret is unbounded.
* `not_exists_swapRegret_le_externalRegret`: no function of the external regret bounds the swap
  regret.

## Implementation notes

Deterministic play puts the weight `1` on one action in each round, `Pi.single a 1`. On three
actions, the plays and losses of the separation repeat with period `6`: in rounds `0`, `1` and
`2` of a period the learner plays `0`, `1` and `2` and loses `1`, while the action played next in
the cycle `0 → 1 → 2 → 0` has loss `0`; in rounds `3`, `4` and `5` it plays `0`, `1` and `2` with
loss `0` and the next action also has loss `0`. Each action loses `3` per period, as the learner
does.

## References

* A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning
  Research* 8 (2007), 1307–1324, Section 2.
* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press, 2007, Chapter 4, Section 4.1 and Exercises 4.1 and 4.2.
-/

@[expose] public section

open Finset

namespace MathlibExt.GameTheory.Regret

/-! ### Swap regret is at most `N` times internal regret -/

section Card

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {T : ℕ}

/-- **Swap regret is at most $N$ times internal regret.** Let $K$ be a nonempty finite set of $N$
actions, $T$ a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds
$t < T$ and actions $i \in K$. Then the swap regret is at most $N$ times the internal regret:

$$R_{\mathrm{swap}}^T \le N \cdot R_{\mathrm{in}}^T.$$

Source: derived here, for the comparison of swap and internal regret of A. Blum and Y. Mansour,
"From External to Internal Regret", *Journal of Machine Learning Research* 8 (2007), 1307–1324
(read in the published article), Section 2, p. 1311, and of their "Learning, Regret Minimization,
and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007
(numbering of the authors' copy, the version read), Exercise 4.1 (p. 28), which is stated there
for probability distributions $p_t$ and losses in $[0, 1]$. -/
theorem swapRegret_le_card_mul_internalRegret (play loss : Fin T → K → ℝ) :
    swapRegret play loss ≤ Fintype.card K * internalRegret play loss := by
  rw [← modificationRegret_id_eq_swapRegret, modificationRegret]
  refine sup'_le _ _ fun δ _ => ?_
  rw [sum_comm]
  calc ∑ i, ∑ t, play t i * (loss t i - loss t (id δ i))
      ≤ ∑ _i : K, internalRegret play loss := by
        refine sum_le_sum fun i _ => ?_
        rw [internalRegret_eq_sup']
        exact le_sup' (fun ab : K × K => ∑ t, play t ab.1 * (loss t ab.1 - loss t ab.2))
          (mem_univ (i, δ i))
    _ = Fintype.card K * internalRegret play loss := by
        rw [sum_const, card_univ, nsmul_eq_mul]

end Card

/-! ### The factor `N - 1` is attained -/

section Tight

variable {N : ℕ} [NeZero N]

-- Uniform play on `N` actions.
private noncomputable def uniformPlay (N : ℕ) : Fin N → Fin N → ℝ := fun _ _ => 1 / N

-- The loss vector that is `0` on the action `0` and `1` on the others, in every round.
private noncomputable def zeroOneLoss (N : ℕ) [NeZero N] : Fin N → Fin N → ℝ :=
  fun _ i => if i = 0 then 0 else 1

-- A sum over the `N` rounds of `1 / N` times a constant is the constant.
private theorem sum_one_div_mul (c : ℝ) : ∑ _t : Fin N, 1 / (N : ℝ) * c = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem isSimplex_uniformPlay (t : Fin N) : IsSimplex (uniformPlay N t) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine (isSimplex_iff _).2 ⟨fun _ => by simp [uniformPlay], ?_⟩
  simp only [uniformPlay, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem zeroOneLoss_mem (t i : Fin N) : zeroOneLoss N t i = 0 ∨ zeroOneLoss N t i = 1 := by
  unfold zeroOneLoss
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zeroOneLoss_nonneg (t i : Fin N) : 0 ≤ zeroOneLoss N t i := by
  rcases zeroOneLoss_mem t i with h | h
  · rw [h]
  · rw [h]; norm_num

private theorem zeroOneLoss_le_one (t i : Fin N) : zeroOneLoss N t i ≤ 1 := by
  rcases zeroOneLoss_mem t i with h | h
  · rw [h]; norm_num
  · rw [h]

private theorem internalRegret_uniformPlay_zeroOneLoss (hN : 2 ≤ N) :
    internalRegret (uniformPlay N) (zeroOneLoss N) = 1 := by
  rw [internalRegret_eq_sup']
  have hterm : ∀ ab : Fin N × Fin N,
      ∑ t, uniformPlay N t ab.1 * (zeroOneLoss N t ab.1 - zeroOneLoss N t ab.2) =
        zeroOneLoss N 0 ab.1 - zeroOneLoss N 0 ab.2 := fun ab => by
    simp only [uniformPlay, zeroOneLoss]
    exact sum_one_div_mul _
  refine le_antisymm (sup'_le _ _ fun ab _ => ?_) ?_
  · rw [hterm]
    linarith [zeroOneLoss_le_one (0 : Fin N) ab.1, zeroOneLoss_nonneg (0 : Fin N) ab.2]
  · have h1 : (⟨1, by omega⟩ : Fin N) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    refine le_trans ?_ (le_sup' _ (mem_univ ((⟨1, by omega⟩ : Fin N), (0 : Fin N))))
    rw [hterm]
    simp [zeroOneLoss, h1]

private theorem swapRegret_uniformPlay_zeroOneLoss :
    swapRegret (uniformPlay N) (zeroOneLoss N) = N - 1 := by
  have hexp : expectedLoss (uniformPlay N) (zeroOneLoss N) = ∑ a : Fin N, zeroOneLoss N 0 a := by
    rw [expectedLoss, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [uniformPlay, zeroOneLoss]
    exact sum_one_div_mul _
  have hsum : ∑ a : Fin N, zeroOneLoss N 0 a = N - 1 := by
    simp only [zeroOneLoss]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one,
      filter_ne' univ (0 : Fin N), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)), Nat.cast_one]
  have hinf : univ.inf' univ_nonempty
      (fun δ : Fin N → Fin N => ∑ t, ∑ a, uniformPlay N t a * zeroOneLoss N t (δ a)) = 0 := by
    refine le_antisymm ?_ (le_inf' _ _ fun δ _ => sum_nonneg fun t _ => sum_nonneg fun a _ =>
      mul_nonneg (by simp [uniformPlay]) (zeroOneLoss_nonneg _ _))
    refine le_trans (inf'_le _ (mem_univ fun _ => (0 : Fin N))) (le_of_eq ?_)
    simp [zeroOneLoss]
  rw [swapRegret, hexp, hsum, hinf, sub_zero]

/-- **Swap regret can be $N - 1$ times internal regret.** Let $N \ge 2$. Over $T = N$ rounds on
$N$ actions, uniform play, $p_t(i) = 1/N$, against the loss vector $(0, 1, \dots, 1)$ in every
round, with loss $0$ on the action $0$ and loss $1$ on the others, plays a probability
distribution in every round and has internal regret exactly $1$ and swap regret exactly $N - 1$.

Source: derived here. A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria",
Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007 (numbering of the
authors' copy, the version read), Section 4.1 (p. 6), note that swap regret can exceed internal
regret by up to a factor $N$, without an example. -/
theorem internalRegret_eq_one_swapRegret_eq_of_uniform (hN : 2 ≤ N) :
    IsSimplex (fun _ : Fin N => 1 / (N : ℝ)) ∧
      internalRegret (fun (_ : Fin N) (_ : Fin N) => 1 / (N : ℝ))
          (fun (_ : Fin N) (i : Fin N) => if i = 0 then (0 : ℝ) else 1) = 1 ∧
        swapRegret (fun (_ : Fin N) (_ : Fin N) => 1 / (N : ℝ))
          (fun (_ : Fin N) (i : Fin N) => if i = 0 then (0 : ℝ) else 1) = N - 1 :=
  ⟨isSimplex_uniformPlay 0, internalRegret_uniformPlay_zeroOneLoss hN,
    swapRegret_uniformPlay_zeroOneLoss⟩

end Tight

/-! ### External regret does not bound swap regret -/

section Separation

-- The round of the period of a round `t`.
private def phase (t : ℕ) : Fin 6 := ⟨t % 6, Nat.mod_lt _ (by norm_num)⟩

-- The action played in each round of a period: `0, 1, 2, 0, 1, 2`.
private def periodAction : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

-- The losses of the three actions in each round of a period: in rounds `0, 1, 2` the played
-- action loses `1` and the next action of the cycle `0 → 1 → 2 → 0` loses `0`; in rounds
-- `3, 4, 5` both lose `0` and the third action loses `1`.
private def periodLoss : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

-- The next action of the cycle `0 → 1 → 2 → 0`.
private def nextAction : Fin 3 → Fin 3 := ![1, 2, 0]

private theorem periodLoss_mem (p : Fin 6) (i : Fin 3) :
    periodLoss p i = 0 ∨ periodLoss p i = 1 := by
  fin_cases p <;> fin_cases i <;> simp [periodLoss]

private theorem periodLoss_nextAction (p : Fin 6) :
    periodLoss p (nextAction (periodAction p)) = 0 := by
  fin_cases p <;> simp [periodLoss, periodAction, nextAction]

-- Each action loses `3` per period.
private theorem sum_periodLoss (i : Fin 3) : ∑ p, periodLoss p i = 3 := by
  fin_cases i <;> simp [Fin.sum_univ_succ, periodLoss] <;> norm_num

-- The played actions lose `3` per period.
private theorem sum_periodLoss_periodAction : ∑ p, periodLoss p (periodAction p) = 3 := by
  simp [Fin.sum_univ_succ, periodLoss, periodAction]
  norm_num

-- A function of the round of the period sums over `6m` rounds to `m` times its sum over a
-- period.
private theorem sum_range_phase (g : Fin 6 → ℝ) (m : ℕ) :
    ∑ t ∈ range (6 * m), g (phase t) = m * ∑ p, g p := by
  have hperiod : ∑ x ∈ range 6, g (phase x) = ∑ p, g p := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => g (phase x)) 6]
    refine sum_congr rfl fun p _ => congrArg g (Fin.ext ?_)
    simp [phase, Nat.mod_eq_of_lt p.isLt]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 6 * (m + 1) = 6 * m + 6 by ring, sum_range_add, ih]
    have : ∑ x ∈ range 6, g (phase (6 * m + x)) = ∑ x ∈ range 6, g (phase x) :=
      sum_congr rfl fun x _ => congrArg g (Fin.ext (by simp [phase]))
    rw [this, hperiod]
    push_cast
    ring

-- The deterministic play of the action `a t` in each round.
private def detPlay {T : ℕ} (a : Fin T → Fin 3) : Fin T → Fin 3 → ℝ := fun t => Pi.single (a t) 1

private theorem expectedLoss_detPlay {T : ℕ} (a : Fin T → Fin 3) (loss : Fin T → Fin 3 → ℝ) :
    expectedLoss (detPlay a) loss = ∑ t, loss t (a t) := by
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (a t) (fun b _ hb => by simp [detPlay, hb]) (by simp)]
  simp [detPlay]

-- With nonnegative losses and next actions of the cycle that always lose `0`, the swap regret of
-- deterministic play is its loss.
private theorem swapRegret_detPlay {T : ℕ} (a : Fin T → Fin 3) (loss : Fin T → Fin 3 → ℝ)
    (h0 : ∀ t i, 0 ≤ loss t i) (hnext : ∀ t, loss t (nextAction (a t)) = 0) :
    swapRegret (detPlay a) loss = ∑ t, loss t (a t) := by
  have hinf : univ.inf' univ_nonempty
      (fun δ : Fin 3 → Fin 3 => ∑ t, ∑ b, detPlay a t b * loss t (δ b)) = 0 := by
    refine le_antisymm ?_ (le_inf' _ _ fun δ _ => sum_nonneg fun t _ => sum_nonneg fun b _ =>
      mul_nonneg (by by_cases hb : b = a t <;> simp [detPlay, hb]) (h0 _ _))
    refine le_trans (inf'_le _ (mem_univ nextAction)) (le_of_eq ?_)
    refine sum_eq_zero fun t _ => ?_
    rw [sum_eq_single (a t) (fun b _ hb => by simp [detPlay, hb]) (by simp)]
    simp [detPlay, hnext t]
  rw [swapRegret, expectedLoss_detPlay, hinf, sub_zero]

private theorem mem_zero_one_nonneg {x : ℝ} (h : x = 0 ∨ x = 1) : 0 ≤ x := by
  rcases h with h | h
  · rw [h]
  · rw [h]; norm_num

/-- **Zero external regret with swap regret $3m$.** On three actions, for every $m \in \mathbb{N}$
there are deterministic plays, each round's weights being the point mass at one action, and
binary losses $\ell_t \in \{0, 1\}^3$ over $T = 6m$ rounds with external regret $0$ and swap
regret $3m$.

Source: derived here, for Exercise 4.2 of A. Blum and Y. Mansour, "Learning, Regret Minimization,
and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007
(numbering of the authors' copy, the version read), p. 28, which asks for an example, even with
three actions, in which the ratio of swap to external regret is unbounded, and gives no proof. -/
theorem exists_externalRegret_eq_zero_swapRegret_eq (m : ℕ) :
    ∃ play loss : Fin (6 * m) → Fin 3 → ℝ, (∀ t, ∃ a, play t = Pi.single a 1) ∧
      (∀ t i, loss t i = 0 ∨ loss t i = 1) ∧ externalRegret play loss = 0 ∧
        swapRegret play loss = 3 * m := by
  have hplayed : ∑ t : Fin (6 * m), periodLoss (phase t) (periodAction (phase t)) = 3 * m := by
    rw [Fin.sum_univ_eq_sum_range (fun t => periodLoss (phase t) (periodAction (phase t))),
      sum_range_phase (fun p => periodLoss p (periodAction p)), sum_periodLoss_periodAction]
    ring
  have hcum : ∀ i, cumulativeLoss (fun t : Fin (6 * m) => periodLoss (phase t)) i = 3 * m := by
    intro i
    rw [cumulativeLoss, Fin.sum_univ_eq_sum_range (fun t => periodLoss (phase t) i),
      sum_range_phase (fun p => periodLoss p i), sum_periodLoss]
    ring
  refine ⟨detPlay fun t => periodAction (phase t), fun t => periodLoss (phase t),
    fun t => ⟨_, rfl⟩, fun t i => periodLoss_mem _ i, ?_, ?_⟩
  · rw [externalRegret, expectedLoss_detPlay, hplayed,
      show univ.inf' univ_nonempty (cumulativeLoss fun t : Fin (6 * m) => periodLoss (phase t)) =
          3 * m from le_antisymm (le_trans (inf'_le _ (mem_univ 0)) (le_of_eq (hcum 0)))
            (le_inf' _ _ fun i _ => le_of_eq (hcum i).symm), sub_self]
  · rw [swapRegret_detPlay (fun t => periodAction (phase t)) (fun t => periodLoss (phase t))
      (fun t i => mem_zero_one_nonneg (periodLoss_mem _ i)) (fun t => periodLoss_nextAction _),
      hplayed]

-- Over `6m + 1` rounds: the periodic rounds before round `6m`, and in round `6m` the play `0` with
-- losses `(1, 0, 0)`.
private def tailAction (m : ℕ) (t : Fin (6 * m + 1)) : Fin 3 :=
  if (t : ℕ) < 6 * m then periodAction (phase t) else 0

private def tailLoss (m : ℕ) (t : Fin (6 * m + 1)) (i : Fin 3) : ℝ :=
  if (t : ℕ) < 6 * m then periodLoss (phase t) i else ![1, 0, 0] i

private theorem tailLoss_mem (m : ℕ) (t : Fin (6 * m + 1)) (i : Fin 3) :
    tailLoss m t i = 0 ∨ tailLoss m t i = 1 := by
  unfold tailLoss
  split_ifs
  · exact periodLoss_mem _ i
  · fin_cases i <;> simp

private theorem tailLoss_nextAction (m : ℕ) (t : Fin (6 * m + 1)) :
    tailLoss m t (nextAction (tailAction m t)) = 0 := by
  unfold tailLoss tailAction
  split_ifs
  · exact periodLoss_nextAction _
  · simp [nextAction]

-- The sum of a function of the rounds over `6m + 1` rounds: the periodic rounds and the last.
private theorem sum_tail (m : ℕ) (f : Fin (6 * m + 1) → ℝ) :
    ∑ t, f t = ∑ t : Fin (6 * m), f t.castSucc + f (Fin.last _) :=
  Fin.sum_univ_castSucc f

/-- **The ratio of swap to external regret is unbounded.** On three actions, for every real $M$
there are a horizon $T$, deterministic plays, each round's weights being the point mass at one
action, and binary losses $\ell_t \in \{0, 1\}^3$ over $T$ rounds with external regret
$R_{\mathrm{ext}}^T > 0$ and swap regret $R_{\mathrm{swap}}^T$ with
$R_{\mathrm{swap}}^T / R_{\mathrm{ext}}^T > M$.

Source: derived here, for Exercise 4.2 of A. Blum and Y. Mansour, "Learning, Regret Minimization,
and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007
(numbering of the authors' copy, the version read), p. 28, which asks for an example, even with
three actions, in which the ratio of swap to external regret is unbounded, and gives no proof. -/
theorem exists_externalRegret_pos_lt_swapRegret_div (M : ℝ) :
    ∃ (T : ℕ) (play loss : Fin T → Fin 3 → ℝ), (∀ t, ∃ a, play t = Pi.single a 1) ∧
      (∀ t i, loss t i = 0 ∨ loss t i = 1) ∧ 0 < externalRegret play loss ∧
        M < swapRegret play loss / externalRegret play loss := by
  set m := ⌈M⌉₊
  have hplayed : ∑ t, tailLoss m t (tailAction m t) = 3 * m + 1 := by
    rw [sum_tail]
    simp only [tailLoss, tailAction, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last,
      lt_irrefl, ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun t => periodLoss (phase t) (periodAction (phase t))),
      sum_range_phase (fun p => periodLoss p (periodAction p)), sum_periodLoss_periodAction]
    simp only [Matrix.cons_val_zero]
    ring
  have hcum : ∀ i, cumulativeLoss (tailLoss m) i = 3 * m + ![1, 0, 0] i := by
    intro i
    rw [cumulativeLoss, sum_tail]
    simp only [tailLoss, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl,
      ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun t => periodLoss (phase t) i),
      sum_range_phase (fun p => periodLoss p i), sum_periodLoss]
    ring
  have hmin : univ.inf' univ_nonempty (cumulativeLoss (tailLoss m)) = 3 * m := by
    refine le_antisymm (le_trans (inf'_le _ (mem_univ 1)) (le_of_eq ?_))
      (le_inf' _ _ fun i _ => ?_)
    · rw [hcum]
      simp
    · rw [hcum]
      fin_cases i <;> simp
  have hext : externalRegret (detPlay (tailAction m)) (tailLoss m) = 1 := by
    rw [externalRegret, expectedLoss_detPlay, hplayed, hmin]
    ring
  have hswap : swapRegret (detPlay (tailAction m)) (tailLoss m) = 3 * m + 1 := by
    rw [swapRegret_detPlay _ _ (fun t i => mem_zero_one_nonneg (tailLoss_mem m t i))
      (tailLoss_nextAction m), hplayed]
  refine ⟨6 * m + 1, detPlay (tailAction m), tailLoss m, fun t => ⟨_, rfl⟩, tailLoss_mem m,
    by rw [hext]; norm_num, ?_⟩
  rw [hswap, hext, div_one]
  have hM : M ≤ m := Nat.le_ceil M
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- **No bound on swap regret in terms of external regret.** On three actions, there is no function
$f : \mathbb{R} \to \mathbb{R}$ with $R_{\mathrm{swap}}^T \le f(R_{\mathrm{ext}}^T)$ for every
horizon $T$, all deterministic plays, each round's weights being the point mass at one action,
and all binary losses $\ell_t \in \{0, 1\}^3$, where $R_{\mathrm{swap}}^T$ is the swap regret and
$R_{\mathrm{ext}}^T$ the external regret.

Source: derived here, for Exercise 4.2 of A. Blum and Y. Mansour, "Learning, Regret Minimization,
and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007
(numbering of the authors' copy, the version read), p. 28, which asks for an example, even with
three actions, in which the ratio of swap to external regret is unbounded, and gives no proof. -/
theorem not_exists_swapRegret_le_externalRegret :
    ¬ ∃ f : ℝ → ℝ, ∀ (T : ℕ) (play loss : Fin T → Fin 3 → ℝ),
      (∀ t, ∃ a, play t = Pi.single a 1) → (∀ t i, loss t i = 0 ∨ loss t i = 1) →
        swapRegret play loss ≤ f (externalRegret play loss) := by
  rintro ⟨f, hf⟩
  obtain ⟨play, loss, hplay, hloss, hext, hswap⟩ :=
    exists_externalRegret_eq_zero_swapRegret_eq (⌈f 0⌉₊ + 1)
  have h := hf _ play loss hplay hloss
  rw [hext, hswap] at h
  have h1 : f 0 ≤ ⌈f 0⌉₊ := Nat.le_ceil _
  push_cast at h
  have h2 : (0 : ℝ) ≤ ⌈f 0⌉₊ := Nat.cast_nonneg _
  linarith

end Separation

end MathlibExt.GameTheory.Regret
