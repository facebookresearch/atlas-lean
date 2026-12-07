/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.RegretBlumMansour
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Blum-Mansour with Hedge copies: swap regret

The Blum–Mansour reduction turns external-regret algorithms into a swap-regret algorithm: run one
copy of an external-regret algorithm for each action `j`, play in each round a stationary
distribution `p_t` of the matrix of the copies' proposals `q_t(j, ·)`, and charge copy `j` the
losses scaled by `p_t(j)`. With copies of Hedge with rate `0 < η ≤ 1` from unit weights and losses
in `[-1, 1]`, the swap regret is at most `η T + N ln N / η` for `N` actions, and at most
`2 √(T N ln N)` for the rate `η = √(N ln N / T)` when `N ≥ 2` and `T ≥ N ln N`
(`swapRegret_hedgeCopies_le`).

## Main definitions

* `hedgePlay η L t`: the distribution that Hedge with rate `η` from unit weights plays in round
  `t` on the losses `L`, proportional to `exp (-η ∑_{s<t} L s a)`.
* `copiesPlay η loss p`: the copies' proposals, copy `j` running Hedge on the scaled losses
  `p s j * loss s a` (`scaledLoss`).

## Main statements

* `swapRegret_hedgeCopies_le`: the two bounds, for every stationary play of the copies' plays,
  and the existence of such plays (`exists_isStationaryPlay_copiesPlay`).

## Proof outline

* `log_sum_exp_step` and `hedge_second_order`: the second-order bound of Hedge from unit weights
  for signed losses with `|η L t a| ≤ 1`, from `e^y ≤ 1 + y + y²` for `|y| ≤ 1`: the expected loss
  is at most the loss of any fixed action plus `η ∑_t ⟨q_t, L_t²⟩ + ln N / η`. The scaled losses
  `p_t(j) ℓ_t` may be negative, which the bound for nonnegative losses
  (`Cslib.MachineLearning.Hedge.algLoss_le_sq`) does not cover; `η ≤ 1` makes
  `|η p_t(j) ℓ_t(a)| ≤ 1`.
* `externalRegret_copiesPlay_le`: the squared scaled losses are at most `p_t(j)`, so copy `j`'s
  external regret is at most `η ∑_t p_t(j) + ln N / η`.
* `swapRegret_copiesPlay_le`: by the Blum–Mansour decomposition
  (`swapRegret_le_sum_externalRegret_scaled`), the swap regret is at most the sum of the copies'
  external regrets, which is at most `η T + N ln N / η` as `∑_j p_t(j) = 1`.
* For the tuned rate, `η T = N ln N / η = √(T N ln N)`, and `T ≥ N ln N` gives `η ≤ 1`.
* `exists_isStationaryPlay_copiesPlay`: the copies' proposals in round `t` depend only on the
  plays of the earlier rounds (`copiesPlay_congr`), so a stationary distribution can be chosen
  round after round (`exists_isStationaryPlay`).

## Conventions

Rounds are counted from `0`: round `t : Fin T` is the source's round `t + 1`. The swap regret,
the scaled losses and stationary plays are those of `MathlibExt.GameTheory.Regret`.

## References

* A. Blum and Y. Mansour, "From external to internal regret", *Journal of Machine Learning
  Research* 8 (2007), 1307-1324.
* T. Roughgarden, CS364A Lecture 18, "From External Regret to Swap Regret and the Minimax Theorem"
  (Stanford, 2013), Theorem 2.1.
* E. Hazan, *Introduction to Online Convex Optimization*, Theorem 1.5 (the second-order bound of
  Hedge), arXiv:1909.05207.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.BlumMansourHedge

open Finset Real MathlibExt.GameTheory.Regret

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {T : ℕ}

/- The cumulative loss of action `a` over the first `m` rounds. -/
def cumLoss (L : Fin T → K → ℝ) (m : ℕ) (a : K) : ℝ :=
  ∑ s ∈ univ.filter (fun s : Fin T ↦ (s : ℕ) < m), L s a

/- The weight of action `a` after the first `m` rounds of Hedge with rate `η` from unit weights,
`exp (-η ∑_{s<m} L s a)`. -/
noncomputable def hedgeWeight (η : ℝ) (L : Fin T → K → ℝ) (m : ℕ) (a : K) : ℝ :=
  exp (-η * cumLoss L m a)

/- The distribution that Hedge plays in round `t`: the weights after the earlier rounds,
normalized. -/
noncomputable def hedgePlay (η : ℝ) (L : Fin T → K → ℝ) (t : Fin T) (a : K) : ℝ :=
  hedgeWeight η L t a / ∑ b, hedgeWeight η L t b

/- The plays of the Hedge copies in the Blum–Mansour construction: copy `j` runs Hedge with rate
`η` from unit weights on the scaled losses `p s j * loss s a`, so its play in round `t` depends
only on the learner's plays `p s` of the earlier rounds. -/
noncomputable def copiesPlay (η : ℝ) (loss p : Fin T → K → ℝ) : Fin T → K → K → ℝ :=
  fun t j ↦ hedgePlay η (scaledLoss p loss j) t

omit [Fintype K] [DecidableEq K] [Nonempty K] in
theorem cumLoss_zero (L : Fin T → K → ℝ) (a : K) : cumLoss L 0 a = 0 := by
  simp [cumLoss]

omit [Fintype K] [DecidableEq K] [Nonempty K] in
theorem cumLoss_succ (L : Fin T → K → ℝ) (t : Fin T) (a : K) :
    cumLoss L ((t : ℕ) + 1) a = cumLoss L t a + L t a := by
  have h : ∀ s : Fin T, (if (s : ℕ) < (t : ℕ) + 1 then L s a else 0) =
      (if (s : ℕ) < t then L s a else 0) + (if s = t then L s a else 0) := by
    intro s
    by_cases hst : s = t
    · subst hst
      simp
    · have hne : (s : ℕ) ≠ t := fun h ↦ hst (Fin.ext h)
      by_cases hlt : (s : ℕ) < t
      · simp [hlt, hst, show (s : ℕ) < (t : ℕ) + 1 by omega]
      · simp [hlt, hst, show ¬ (s : ℕ) < (t : ℕ) + 1 by omega]
  simp only [cumLoss, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun s _ ↦ h s, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (mem_univ t)]

omit [Fintype K] [DecidableEq K] [Nonempty K] in
theorem cumLoss_horizon (L : Fin T → K → ℝ) (a : K) : cumLoss L T a = ∑ t, L t a := by
  simp [cumLoss]

omit [DecidableEq K] in
theorem sum_hedgeWeight_pos (η : ℝ) (L : Fin T → K → ℝ) (m : ℕ) :
    0 < ∑ b, hedgeWeight η L m b :=
  Finset.sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

omit [DecidableEq K] in
theorem isSimplex_hedgePlay (η : ℝ) (L : Fin T → K → ℝ) (t : Fin T) :
    IsSimplex (hedgePlay η L t) := by
  have hW := sum_hedgeWeight_pos η L t
  refine (isSimplex_iff _).2 ⟨fun a ↦ div_nonneg (exp_pos _).le hW.le, ?_⟩
  simp only [hedgePlay, ← Finset.sum_div]
  exact div_self hW.ne'

/- `exp y ≤ 1 + y + y²` for `|y| ≤ 1`. -/
private theorem exp_le_one_add_add_sq {y : ℝ} (hy : |y| ≤ 1) : exp y ≤ 1 + y + y ^ 2 := by
  have := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hy)
  linarith

omit [DecidableEq K] in
/- One round of Hedge with signed losses: if `|η L a| ≤ 1` for every action, the logarithm of the
total weight grows by at most `-η ⟨q, L⟩ + η² ⟨q, L²⟩`, where `q` is the played distribution. -/
theorem log_sum_exp_step (η : ℝ) (C L : K → ℝ) (hL : ∀ a, |η * L a| ≤ 1) :
    log (∑ a, exp (-η * (C a + L a))) - log (∑ a, exp (-η * C a)) ≤
      -η * ∑ a, exp (-η * C a) / (∑ b, exp (-η * C b)) * L a +
        η ^ 2 * ∑ a, exp (-η * C a) / (∑ b, exp (-η * C b)) * L a ^ 2 := by
  set W := ∑ b, exp (-η * C b) with hW
  have hW0 : 0 < W := Finset.sum_pos (fun b _ ↦ exp_pos _) univ_nonempty
  set x := -η * ∑ a, exp (-η * C a) / W * L a +
    η ^ 2 * ∑ a, exp (-η * C a) / W * L a ^ 2 with hx
  have h1 : ∑ a, exp (-η * (C a + L a)) ≤ W * (1 + x) := by
    calc ∑ a, exp (-η * (C a + L a))
        ≤ ∑ a, exp (-η * C a) * (1 + -η * L a + (-η * L a) ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [mul_add, exp_add]
          refine mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq ?_) (exp_pos _).le
          rw [neg_mul, abs_neg]
          exact hL a
      _ = W * (1 + x) := by
          have hA : ∑ a, exp (-η * C a) / W * L a = (∑ a, exp (-η * C a) * L a) / W := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          have hB : ∑ a, exp (-η * C a) / W * L a ^ 2 =
              (∑ a, exp (-η * C a) * L a ^ 2) / W := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          rw [Finset.sum_congr rfl fun a _ ↦ (show exp (-η * C a) * (1 + -η * L a + (-η * L a) ^ 2)
              = exp (-η * C a) + -η * (exp (-η * C a) * L a) +
                η ^ 2 * (exp (-η * C a) * L a ^ 2) by ring),
            Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hx, hA, hB, ← hW]
          field_simp
          ring
  have h2 : W * (1 + x) ≤ W * exp x := by
    have := add_one_le_exp x
    exact mul_le_mul_of_nonneg_left (by linarith) hW0.le
  have hpos : 0 < ∑ a, exp (-η * (C a + L a)) :=
    Finset.sum_pos (fun a _ ↦ exp_pos _) univ_nonempty
  have := log_le_log hpos (h1.trans h2)
  rw [log_mul hW0.ne' (exp_pos _).ne', log_exp] at this
  linarith

omit [DecidableEq K] in
/- The second-order bound for Hedge from unit weights with signed losses: if `η > 0` and
`|η L t a| ≤ 1` for every round and action, then for every action `i`, the expected loss of Hedge
is at most `∑_t L t i + η ∑_t ⟨q_t, L_t²⟩ + log |K| / η`. -/
theorem hedge_second_order (η : ℝ) (hη : 0 < η) (L : Fin T → K → ℝ)
    (hL : ∀ t a, |η * L t a| ≤ 1) (i : K) :
    ∑ t, ∑ a, hedgePlay η L t a * L t a ≤
      ∑ t, L t i + η * ∑ t, ∑ a, hedgePlay η L t a * L t a ^ 2 +
        log (Fintype.card K) / η := by
  set Φ : ℕ → ℝ := fun m ↦ log (∑ a, hedgeWeight η L m a) with hΦ
  have hstep : ∀ t : Fin T, Φ ((t : ℕ) + 1) - Φ t ≤
      -η * ∑ a, hedgePlay η L t a * L t a + η ^ 2 * ∑ a, hedgePlay η L t a * L t a ^ 2 := by
    intro t
    have := log_sum_exp_step η (fun a ↦ cumLoss L t a) (fun a ↦ L t a) (hL t)
    simp only [hΦ, hedgeWeight, hedgePlay, cumLoss_succ]
    exact this
  have htel : ∑ t : Fin T, (Φ ((t : ℕ) + 1) - Φ t) = Φ T - Φ 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ Φ (m + 1) - Φ m), Finset.sum_range_sub]
  have h0 : Φ 0 = log (Fintype.card K) := by
    simp [hΦ, hedgeWeight, cumLoss_zero]
  have hT : -η * ∑ t, L t i ≤ Φ T := by
    have hle : hedgeWeight η L T i ≤ ∑ a, hedgeWeight η L T a :=
      Finset.single_le_sum (f := fun a ↦ hedgeWeight η L T a) (fun a _ ↦ (exp_pos _).le)
        (mem_univ i)
    have := log_le_log (exp_pos _) hle
    rw [hΦ]
    simp only [hedgeWeight, log_exp, cumLoss_horizon] at this ⊢
    exact this
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ univ) ↦ hstep t
  rw [htel, h0, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have key : η * ∑ t, ∑ a, hedgePlay η L t a * L t a ≤
      η * (∑ t, L t i + η * ∑ t, ∑ a, hedgePlay η L t a * L t a ^ 2 +
        log (Fintype.card K) / η) := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hη

omit [DecidableEq K] in
theorem isSimplex_copiesPlay (η : ℝ) (loss p : Fin T → K → ℝ) (t : Fin T) (j : K) :
    IsSimplex (copiesPlay η loss p t j) :=
  isSimplex_hedgePlay η _ t

omit [DecidableEq K] in
/- The external regret of copy `j` on its scaled losses: if the learner's plays are
distributions, the losses lie in `[-1, 1]` and `0 < η ≤ 1`, it is at most
`η ∑_t p_t(j) + log |K| / η`. -/
theorem externalRegret_copiesPlay_le (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (loss p : Fin T → K → ℝ) (hloss : ∀ t a, loss t a ∈ Set.Icc (-1 : ℝ) 1)
    (hp : ∀ t, IsSimplex (p t)) (j : K) :
    externalRegret (fun t ↦ copiesPlay η loss p t j) (scaledLoss p loss j) ≤
      η * ∑ t, p t j + log (Fintype.card K) / η := by
  set L := scaledLoss p loss j with hLdef
  have hp01 : ∀ t, 0 ≤ p t j ∧ p t j ≤ 1 := by
    intro t
    obtain ⟨h0, h1⟩ := (isSimplex_iff _).1 (hp t)
    exact ⟨h0 j, h1 ▸ Finset.single_le_sum (fun a _ ↦ h0 a) (mem_univ j)⟩
  have hL : ∀ t a, |η * L t a| ≤ 1 := by
    intro t a
    rw [hLdef, scaledLoss, abs_mul, abs_mul, abs_of_pos hη0, abs_of_nonneg (hp01 t).1]
    have h1 : |loss t a| ≤ 1 := abs_le.2 (hloss t a)
    have := mul_le_mul hη1 (mul_le_mul (hp01 t).2 h1 (abs_nonneg _) zero_le_one)
      (mul_nonneg (hp01 t).1 (abs_nonneg _)) zero_le_one
    simpa using this
  have hsq : ∀ t, ∑ a, hedgePlay η L t a * L t a ^ 2 ≤ p t j := by
    intro t
    obtain ⟨hq0, hq1⟩ := (isSimplex_iff _).1 (isSimplex_hedgePlay η L t)
    calc ∑ a, hedgePlay η L t a * L t a ^ 2 ≤ ∑ a, hedgePlay η L t a * p t j := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hq0 a)
          have h1 : loss t a ^ 2 ≤ 1 := by
            have := abs_le.2 (hloss t a)
            nlinarith [abs_nonneg (loss t a), sq_abs (loss t a)]
          rw [hLdef, scaledLoss, mul_pow]
          nlinarith [(hp01 t).1, (hp01 t).2, sq_nonneg (loss t a)]
      _ = p t j := by rw [← Finset.sum_mul, hq1, one_mul]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty (cumulativeLoss L)
  have hmain := hedge_second_order η hη0 L hL i
  have hS2 : η * ∑ t, ∑ a, hedgePlay η L t a * L t a ^ 2 ≤ η * ∑ t, p t j :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hsq t) hη0.le
  simp only [externalRegret, expectedLoss, hi, cumulativeLoss, copiesPlay]
  rw [← hLdef]
  linarith

/- The swap regret of the Blum–Mansour learner with Hedge copies: for every stationary play of
the copies' plays, with losses in `[-1, 1]` and `0 < η ≤ 1`, the swap regret is at most
`η T + |K| log |K| / η`. -/
theorem swapRegret_copiesPlay_le (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (loss p : Fin T → K → ℝ) (hloss : ∀ t a, loss t a ∈ Set.Icc (-1 : ℝ) 1)
    (hp : IsStationaryPlay (copiesPlay η loss p) p) :
    swapRegret p loss ≤ η * T + Fintype.card K * log (Fintype.card K) / η := by
  have hdec := swapRegret_le_sum_externalRegret_scaled (copiesPlay η loss p) p loss hp
  have hcopy : ∀ j, externalRegret (fun t ↦ copiesPlay η loss p t j) (scaledLoss p loss j) ≤
      η * ∑ t, p t j + log (Fintype.card K) / η :=
    externalRegret_copiesPlay_le η hη0 hη1 loss p hloss hp.2.1
  have hsum1 : ∑ j : K, ∑ t, p t j = T := by
    rw [Finset.sum_comm]
    have : ∀ t, ∑ j, p t j = 1 := fun t ↦ ((isSimplex_iff _).1 (hp.2.1 t)).2
    simp [this]
  calc swapRegret p loss
      ≤ ∑ j, externalRegret (fun t ↦ copiesPlay η loss p t j) (scaledLoss p loss j) := hdec
    _ ≤ ∑ j : K, (η * ∑ t, p t j + log (Fintype.card K) / η) :=
        Finset.sum_le_sum fun j _ ↦ hcopy j
    _ = η * T + Fintype.card K * log (Fintype.card K) / η := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_div_assoc]

omit [DecidableEq K] [Nonempty K] in
/- The copies' plays in round `t` depend only on the learner's plays of the earlier rounds. -/
theorem copiesPlay_congr (η : ℝ) (loss : Fin T → K → ℝ) {p p' : Fin T → K → ℝ} (t : Fin T)
    (h : ∀ s : Fin T, (s : ℕ) < t → p s = p' s) :
    copiesPlay η loss p t = copiesPlay η loss p' t := by
  have hc : ∀ j a, cumLoss (scaledLoss p loss j) t a = cumLoss (scaledLoss p' loss j) t a := by
    intro j a
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [scaledLoss, scaledLoss, h s (Finset.mem_filter.1 hs).2]
  funext j a
  simp only [copiesPlay, hedgePlay, hedgeWeight, hc]

omit [DecidableEq K] in
/- Stationary plays of the Hedge copies exist: choosing, round after round, a stationary
distribution of the copies' plays, which depend only on the earlier rounds, gives one. -/
theorem exists_isStationaryPlay_copiesPlay (η : ℝ) (loss : Fin T → K → ℝ) :
    ∃ p : Fin T → K → ℝ, IsStationaryPlay (copiesPlay η loss p) p := by
  have key : ∀ m ≤ T, ∃ p : Fin T → K → ℝ, ∀ t : Fin T, (t : ℕ) < m →
      IsSimplex (p t) ∧ ∀ i, p t i = ∑ j, p t j * copiesPlay η loss p t j i := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨fun _ _ ↦ 0, fun t ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨p₀, hp₀⟩ := exists_isStationaryPlay (copiesPlay η loss p)
        (isSimplex_copiesPlay η loss p)
      set tm : Fin T := ⟨m, hm⟩ with htm
      set p' := Function.update p tm (p₀ tm) with hp'
      have hagree : ∀ s : Fin T, (s : ℕ) < m → p' s = p s := by
        intro s hs
        rw [hp', Function.update_of_ne]
        exact fun h ↦ by rw [h] at hs; exact lt_irrefl _ hs
      refine ⟨p', fun t ht ↦ ?_⟩
      have hq : copiesPlay η loss p' t = copiesPlay η loss p t :=
        copiesPlay_congr η loss t fun s hs ↦ hagree s (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
      · rw [hq, hagree t ht]
        exact hp t ht
      · have htt : t = tm := Fin.ext ht
        subst htt
        rw [hq, hp', Function.update_self]
        exact ⟨hp₀.2.1 _, hp₀.2.2 _⟩
  obtain ⟨p, hp⟩ := key T le_rfl
  exact ⟨p, isSimplex_copiesPlay η loss p, fun t ↦ (hp t t.isLt).1, fun t ↦ (hp t t.isLt).2⟩

/-- **Blum-Mansour with Hedge copies: swap regret $\eta T + N\ln N/\eta$ and
$2\sqrt{T N \ln N}$.** Let `K` be a finite nonempty set of `N = |K| ≥ 1` actions, `T` a
horizon and `ℓ_0, …, ℓ_{T-1}` losses in `[-1, 1]^K`. Run `N` copies of Hedge with rate `η`, one
copy `j` for each action, each from unit weights: copy `j` keeps
weights `w_t^j(a)`, with `w_0^j(a) = 1` and `w_{t+1}^j(a) = w_t^j(a) exp(-η p_t(j) ℓ_t(a))`, and
in round `t` proposes the distribution `q_t(j, a) = w_t^j(a) / ∑_b w_t^j(b)` (`copiesPlay`). The
learner plays, in round `t`, any stationary distribution `p_t` of the row-stochastic matrix `q_t`
(`p_t = p_t q_t`), and copy `j` is charged the scaled losses `p_t(j) ℓ_t` (`scaledLoss`): the
plays `p` form a stationary play of the copies' plays (`IsStationaryPlay`). Then:
* for every rate `0 < η ≤ 1`, every such play `p` and every map `δ : K → K`,
  `∑_{t<T} ⟨p_t, ℓ_t⟩ ≤ ∑_{t<T} ∑_i p_t(i) ℓ_t(δ(i)) + η T + N ln N / η`;
* for `N ≥ 2` and `T ≥ N ln N`, with the rate `η = √(N ln N / T)`, every such play has swap
  regret (`swapRegret`) at most `2 √(T N ln N)`;
* for every rate `η`, such plays exist: the copies' proposals in a round depend only on the
  earlier rounds, and every row-stochastic matrix has a stationary distribution, so one can be
  chosen round after round.

The bounds hold whichever stationary distribution is chosen in each round. -/
theorem swapRegret_hedgeCopies_le (loss : Fin T → K → ℝ)
    (hloss : ∀ t a, loss t a ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ p : Fin T → K → ℝ,
      IsStationaryPlay (copiesPlay η loss p) p → ∀ δ : K → K,
        ∑ t, ∑ a, p t a * loss t a ≤ ∑ t, ∑ i, p t i * loss t (δ i) + η * T +
          Fintype.card K * log (Fintype.card K) / η) ∧
    (2 ≤ Fintype.card K → Fintype.card K * log (Fintype.card K) ≤ T →
      ∀ p : Fin T → K → ℝ,
        IsStationaryPlay
          (copiesPlay (√(Fintype.card K * log (Fintype.card K) / T)) loss p) p →
        swapRegret p loss ≤ 2 * √(T * Fintype.card K * log (Fintype.card K))) ∧
    ∀ η : ℝ, ∃ p : Fin T → K → ℝ, IsStationaryPlay (copiesPlay η loss p) p := by
  refine ⟨fun η hη0 hη1 p hp δ ↦ ?_, fun hN hT p hp ↦ ?_,
    fun η ↦ exists_isStationaryPlay_copiesPlay η loss⟩
  · have h := swapRegret_copiesPlay_le η hη0 hη1 loss p hloss hp
    have hδ : Finset.univ.inf' Finset.univ_nonempty
        (fun δ : K → K ↦ ∑ t, ∑ a, p t a * loss t (δ a)) ≤ ∑ t, ∑ i, p t i * loss t (δ i) :=
      Finset.inf'_le _ (mem_univ δ)
    simp only [swapRegret, expectedLoss] at h
    linarith
  · set c : ℝ := Fintype.card K * log (Fintype.card K) with hc
    have hN2 : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hN
    have hc0 : 0 < c := mul_pos (by linarith) (log_pos (by linarith))
    have hT0 : (0 : ℝ) < T := hc0.trans_le hT
    set s : ℝ := √(c * T) with hs
    have hs0 : 0 < s := sqrt_pos.2 (mul_pos hc0 hT0)
    have hss : s ^ 2 = c * T := sq_sqrt (mul_pos hc0 hT0).le
    have hη : √(c / T) = s / T := by
      rw [sqrt_eq_iff_mul_self_eq_of_pos (div_pos hs0 hT0)]
      field_simp
      nlinarith [hss]
    have hη0 : 0 < √(c / T) := sqrt_pos.2 (div_pos hc0 hT0)
    have hη1 : √(c / T) ≤ 1 := by
      rw [sqrt_le_one]
      exact (div_le_one hT0).2 hT
    have h := swapRegret_copiesPlay_le _ hη0 hη1 loss p hloss hp
    have hval : √(c / T) * T + c / √(c / T) = 2 * s := by
      rw [hη]
      field_simp
      nlinarith [hss]
    have hs' : √((T : ℝ) * Fintype.card K * log (Fintype.card K)) = s := by
      rw [hs, hc]
      ring_nf
    rw [hs']
    linarith [hval]

end Cslib.MachineLearning.BlumMansourHedge
