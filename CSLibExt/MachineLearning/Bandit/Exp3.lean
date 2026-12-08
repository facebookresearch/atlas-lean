/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exp3 with uniform mixing: weak regret

Exp3 (Auer, Cesa-Bianchi, Freund and Schapire) is a policy for a `k`-armed oblivious adversarial
bandit. With mixing parameter `γ ∈ (0, 1]` it keeps weights `w_t(a)`, starting from `w_0(a) = 1`,
plays the arm `I_t` drawn from `p_t(a) = (1 - γ) w_t(a) / ∑_b w_t(b) + γ / k`, observes the reward
`x_{t,I_t}` of that arm only, forms the importance-weighted estimate
`ĝ_t(a) = x_{t,I_t} 1[a = I_t] / p_t(I_t)` and updates `w_{t+1}(a) = w_t(a) exp(γ ĝ_t(a) / k)`.
On a reward table with rewards in `[0, 1]`, its weak regret is at most
`(e - 1) γ G_max + k ln k / γ`, and a choice of `γ` depending only on `k` and the horizon `T`
gives at most `2 √((e - 1) T k ln k)` (`regret_exp3_le`).

## Main definitions

* `exp3Prob γ S`: the probabilities `p_t` when the estimated cumulative rewards are `S`, that is
  for the weights `w_t(a) = exp (γ / k * S a)`.
* `exp3Est γ t h`: the estimated cumulative rewards `∑_{s<t} ĝ_s` after a history `h` of `t`
  rounds.
* `exp3 γ`: Exp3, a policy in the sense of `Policy`.

## Main statements

* `regret_exp3_le`: the weak-regret bound of Exp3 for every `γ ∈ (0, 1]`, and the bound
  `2 √((e - 1) T k ln k)` for a tuned `γ`.

## Proof outline

* `expect_exp3Est`: under the action law of Exp3, the expected estimated cumulative reward of each
  arm is its cumulative reward (the estimates are unbiased), by `expect_actionLaw_succ`.
* `exp3_step` and `exp3_potential`: along every arm sequence, `(1 - γ)` times the growth of
  `ln ∑_a w_t(a)` is at most `γ / k` times the reward collected plus `(e - 2) (γ / k)²` times the
  sum of the estimates, from `e^y ≤ 1 + y + (e - 2) y²` for `0 ≤ y ≤ 1` (as `γ ĝ_t(a) / k ≤ 1`),
  from `ln y ≤ y - 1`, and from `(1 - γ) w_t(a) / ∑_b w_t(b) ≤ p_t(a)`.
* `regret_exp3_le_of_mem`: bounding `ln ∑_a w_T(a)` below by the weight of the best arm and taking
  expectations gives the first bound.
* For the tuned bound, with `k ≥ 2` and `T ≥ 1`, take `γ = √(k ln k / ((e - 1) T))` when it is at
  most `1`, which gives `2 √((e - 1) T k ln k)` with `G_max ≤ T`; otherwise take `γ = 1`, where the
  regret is at most `T ≤ 2 √((e - 1) T k ln k)`. With one arm or zero rounds the regret is `0`.

## Conventions

Rounds and arms are counted from `0`, as in the module
`CSLibExt.MachineLearning.Bandit.ObliviousAdversarial`: the round `t` of the source is stored as
`t - 1` and the arm `a` as `a - 1`. The mixing parameter
is an element of `Set.Ioc 0 1`.

## References

* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The nonstochastic multiarmed bandit
  problem*, SIAM Journal on Computing 32 (2002), Section 3 (algorithm Exp3, Theorem 3.1 and
  Corollary 3.2).
* S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed
  Bandit Problems*, Foundations and Trends in Machine Learning 5 (2012), Section 3.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ}

/- The probabilities of Exp3 with mixing parameter `γ` when the estimated cumulative rewards are
`S`: `(1 - γ) w(a) / ∑_b w(b) + γ / k` with the weights `w(a) = exp (γ / k * S a)`. -/
noncomputable def exp3Prob (γ : ℝ) (S : Fin k → ℝ) (a : Fin k) : ℝ :=
  (1 - γ) * (Real.exp (γ / k * S a) / ∑ b, Real.exp (γ / k * S b)) + γ / k

/- The estimated cumulative rewards of Exp3 after the rounds of a history: the sum over the rounds
of the importance-weighted estimates, which add the observed reward divided by the probability of
the arm played to that arm. -/
noncomputable def exp3Est (γ : ℝ) : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ
  | 0, _ => 0
  | t + 1, h => fun a ↦ exp3Est γ t (Fin.init h) a +
      if a = (h (Fin.last t)).1 then
        (h (Fin.last t)).2 / exp3Prob γ (exp3Est γ t (Fin.init h)) a
      else 0

theorem exp3Prob_ge [NeZero k] {γ : ℝ} (hγ1 : γ ≤ 1) (S : Fin k → ℝ) (a : Fin k) :
    γ / k ≤ exp3Prob γ S a := by
  have hW : 0 < ∑ b, Real.exp (γ / k * S b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) univ_nonempty
  have : 0 ≤ (1 - γ) * (Real.exp (γ / k * S a) / ∑ b, Real.exp (γ / k * S b)) :=
    mul_nonneg (by linarith) (div_nonneg (Real.exp_pos _).le hW.le)
  unfold exp3Prob
  linarith

theorem exp3Prob_pos [NeZero k] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (S : Fin k → ℝ)
    (a : Fin k) : 0 < exp3Prob γ S a := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  exact (div_pos hγ0 hk).trans_le (exp3Prob_ge hγ1 S a)

theorem sum_exp3Prob [NeZero k] (γ : ℝ) (S : Fin k → ℝ) : ∑ a, exp3Prob γ S a = 1 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hW : (∑ b, Real.exp (γ / k * S b)) ≠ 0 :=
    (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) univ_nonempty).ne'
  simp only [exp3Prob, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    div_self hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/- Exp3 with mixing parameter `γ ∈ (0, 1]`: at a history `h` of `t` rounds it draws the arm `a`
with probability `exp3Prob γ (exp3Est γ t h) a`. -/
noncomputable def exp3 [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) : Policy k := fun t h ↦
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (exp3Prob γ (exp3Est γ t h) a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (exp3Prob_pos γ.2.1 γ.2.2 _ a).le,
      sum_exp3Prob, ENNReal.ofReal_one])

theorem exp3_apply_toReal [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) (t : ℕ) (h : Fin t → Fin k × ℝ)
    (a : Fin k) : (exp3 γ t h a).toReal = exp3Prob γ (exp3Est γ t h) a := by
  rw [exp3, PMF.ofFintype_apply, ENNReal.toReal_ofReal (exp3Prob_pos γ.2.1 γ.2.2 _ a).le]

theorem expect_exp3 [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) (t : ℕ) (h : Fin t → Fin k × ℝ)
    (f : Fin k → ℝ) : (exp3 γ t h).expect f = ∑ a, exp3Prob γ (exp3Est γ t h) a * f a := by
  rw [PMF.expect_eq_sum]
  simp_rw [exp3_apply_toReal]

/- `exp y ≤ 1 + y + (e - 2) y²` for `0 ≤ y ≤ 1`, from the exponential series: `y ^ n ≤ y ^ 2`
for `n ≥ 2`. -/
private theorem exp_le_one_add_add_sq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + y + (Real.exp 1 - 2) * y ^ 2 := by
  have hs : ∀ z : ℝ, HasSum (fun n : ℕ ↦ z ^ n / n.factorial) (Real.exp z) := fun z ↦ by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have h1 : HasSum (fun n : ℕ ↦ y ^ 2 * (1 / n.factorial) +
      ((if n = 0 then 1 - y ^ 2 else 0) + (if n = 1 then y - y ^ 2 else 0)))
      (y ^ 2 * Real.exp 1 + ((1 - y ^ 2) + (y - y ^ 2))) := by
    refine ((hs 1).mul_left (y ^ 2) |>.congr_fun ?_).add
      ((hasSum_ite_eq 0 (1 - y ^ 2)).add (hasSum_ite_eq 1 (y - y ^ 2)))
    intro n
    simp
  have hle : ∀ n : ℕ, y ^ n / n.factorial ≤ y ^ 2 * (1 / n.factorial) +
      ((if n = 0 then 1 - y ^ 2 else 0) + (if n = 1 then y - y ^ 2 else 0)) := by
    intro n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hf : (0 : ℝ) < (n + 1 + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
      have hp : y ^ (n + 1 + 1) ≤ y ^ 2 := pow_le_pow_of_le_one hy0 hy1 (by omega)
      rw [ite_eq_right (show n + 1 + 1 ≠ 0 by omega), ite_eq_right (show n + 1 + 1 ≠ 1 by omega),
        add_zero, add_zero, mul_one_div]
      exact div_le_div_of_nonneg_right hp hf.le
  have := hasSum_le hle (hs y) h1
  linarith

/- The history of playing the arms `a` then the arm `i` is the history of `a` on the first rounds of
the table, followed by `i` and its reward in the last round. -/
theorem history_snoc {T : ℕ} (x : Fin (T + 1) → Fin k → ℝ) (a : Fin T → Fin k) (i : Fin k) :
    history x (Fin.snoc a i : Fin (T + 1) → Fin k) =
      Fin.snoc (history (Fin.init x) a) (i, x (Fin.last T) i) := by
  funext s
  induction s using Fin.lastCases with
  | last => simp
  | cast s => simp [Fin.init]

theorem exp3Est_snoc (γ : ℝ) {t : ℕ} (h : Fin t → Fin k × ℝ) (q : Fin k × ℝ) :
    exp3Est γ (t + 1) (Fin.snoc h q) = fun a ↦ exp3Est γ t h a +
      if a = q.1 then q.2 / exp3Prob γ (exp3Est γ t h) a else 0 := by
  simp only [exp3Est, Fin.init_snoc, Fin.snoc_last]

/- The expectation of a function plus a constant. -/
private theorem expect_add_const {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    p.expect (fun a ↦ f a + c) = p.expect f + c := by
  have := Fintype.ofFinite α
  have : (fun a ↦ f a + c) = f + fun _ ↦ c := rfl
  rw [this, PMF.expect_add, PMF.expect_const]

/- Unbiasedness: under the action law of Exp3, the expected estimated cumulative reward of an arm
is its cumulative reward. -/
theorem expect_exp3Est [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) :
    ∀ {T : ℕ} (x : Fin T → Fin k → ℝ) (j : Fin k),
      (actionLaw (exp3 γ) x).expect (fun a ↦ exp3Est γ T (history x a) j) = ∑ t, x t j
  | 0, x, j => by simp [exp3Est, PMF.expect_const]
  | T + 1, x, j => by
    rw [expect_actionLaw_succ]
    have inner : ∀ a' : Fin T → Fin k,
        (exp3 γ T (history (Fin.init x) a')).expect
            (fun i ↦ exp3Est γ (T + 1) (history x (Fin.snoc a' i)) j) =
          exp3Est γ T (history (Fin.init x) a') j + x (Fin.last T) j := by
      intro a'
      have hp := exp3Prob_pos γ.2.1 γ.2.2 (exp3Est γ T (history (Fin.init x) a')) j
      rw [expect_exp3]
      simp_rw [history_snoc, exp3Est_snoc]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_exp3Prob, one_mul]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right (Ne.symm hb), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left rfl, mul_div_cancel₀ _ hp.ne']
    simp_rw [inner]
    rw [expect_add_const, expect_exp3Est γ (Fin.init x) j, Fin.sum_univ_castSucc]
    rfl

private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  linarith

/- One round of the potential argument, for `γ ∈ (0, 1]`: if the estimate of arm `i` grows by
`r / p_i`, where `r ∈ [0, 1]` is its reward and `p_i` its probability, then `(1 - γ)` times the
growth of the logarithm of the total weight is at most `γ / k * r + (e - 2) (γ / k)² (r / p_i)`. -/
theorem exp3_step [NeZero k] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (S : Fin k → ℝ) (i : Fin k)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - γ) * (Real.log (∑ j, Real.exp (γ / k * (S j +
        if j = i then r / exp3Prob γ S j else 0))) -
      Real.log (∑ j, Real.exp (γ / k * S j))) ≤
      γ / k * r + (Real.exp 1 - 2) * (γ / k) ^ 2 * (r / exp3Prob γ S i) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  set η := γ / k with hη
  have hη0 : 0 < η := div_pos hγ0 hk
  set p := exp3Prob γ S i with hp
  have hpη : η ≤ p := exp3Prob_ge hγ1 S i
  have hp0 : 0 < p := hη0.trans_le hpη
  set g := r / p with hg
  have hg0 : 0 ≤ g := div_nonneg hr0 hp0.le
  have hηg1 : η * g ≤ 1 := by
    rw [hg, ← mul_div_assoc, div_le_one hp0]
    nlinarith
  set W := ∑ j, Real.exp (η * S j) with hW
  have hW0 : 0 < W := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty
  set w := Real.exp (η * S i) with hw
  have hsum : ∑ j, Real.exp (η * (S j + if j = i then r / exp3Prob γ S j else 0)) =
      W + w * (Real.exp (η * g) - 1) := by
    have : ∀ j, Real.exp (η * (S j + if j = i then r / exp3Prob γ S j else 0)) =
        Real.exp (η * S j) + if j = i then w * (Real.exp (η * g) - 1) else 0 := by
      intro j
      split_ifs with hj
      · subst hj
        rw [mul_add, Real.exp_add]
        ring
      · simp
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  rw [hsum]
  set q := w / W with hq
  have hq0 : 0 ≤ q := div_nonneg (Real.exp_pos _).le hW0.le
  have hpq : (1 - γ) * q ≤ p := by
    have : p = (1 - γ) * q + η := rfl
    linarith
  have hexp := exp_le_one_add_add_sq (mul_nonneg hη0.le hg0) hηg1
  have hlog : Real.log (W + w * (Real.exp (η * g) - 1)) - Real.log W ≤
      q * (Real.exp (η * g) - 1) := by
    have hpos : 0 < W + w * (Real.exp (η * g) - 1) := by
      have : 0 ≤ Real.exp (η * g) - 1 := by
        linarith [Real.add_one_le_exp (η * g), mul_nonneg hη0.le hg0]
      positivity
    rw [← Real.log_div hpos.ne' hW0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hpos hW0)).trans (le_of_eq ?_)
    rw [hq]
    field_simp
    ring
  have he2 : 0 ≤ Real.exp 1 - 2 := by linarith [two_lt_exp_one]
  have hbr : 0 ≤ η * g + (Real.exp 1 - 2) * (η * g) ^ 2 := by positivity
  calc (1 - γ) * (Real.log (W + w * (Real.exp (η * g) - 1)) - Real.log W)
      ≤ (1 - γ) * (q * (Real.exp (η * g) - 1)) :=
        mul_le_mul_of_nonneg_left hlog (by linarith)
    _ ≤ (1 - γ) * (q * (η * g + (Real.exp 1 - 2) * (η * g) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hq0) (by linarith)
        linarith
    _ = ((1 - γ) * q) * (η * g + (Real.exp 1 - 2) * (η * g) ^ 2) := by ring
    _ ≤ p * (η * g + (Real.exp 1 - 2) * (η * g) ^ 2) := mul_le_mul_of_nonneg_right hpq hbr
    _ = η * r + (Real.exp 1 - 2) * η ^ 2 * (r * g) := by
        rw [hg]
        field_simp
    _ ≤ η * r + (Real.exp 1 - 2) * η ^ 2 * g := by
        have : r * g ≤ g := by nlinarith
        have : 0 ≤ (Real.exp 1 - 2) * η ^ 2 := by positivity
        nlinarith

/- The potential bound along one arm sequence, on a table with rewards in `[0, 1]`: `(1 - γ)` times
the growth of the logarithm of the total weight over the `T` rounds is at most `γ / k` times the
total reward collected plus `(e - 2) (γ / k)²` times the sum of the estimated cumulative
rewards. -/
theorem exp3_potential [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) :
    ∀ {T : ℕ} (x : Fin T → Fin k → ℝ), (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ a : Fin T → Fin k,
        (1 - (γ : ℝ)) * (Real.log (∑ j, Real.exp (γ / k * exp3Est γ T (history x a) j)) -
          Real.log k) ≤
        γ / k * ∑ t, x t (a t) +
          (Real.exp 1 - 2) * (γ / k) ^ 2 * ∑ j, exp3Est γ T (history x a) j
  | 0, x, _, a => by simp [exp3Est]
  | T + 1, x, hx, a => by
    have IH := exp3_potential γ (Fin.init x) (fun t i ↦ hx _ _) (Fin.init a)
    set S := exp3Est γ T (history (Fin.init x) (Fin.init a)) with hS
    have step := exp3_step γ.2.1 γ.2.2 S (a (Fin.last T)) (hx (Fin.last T) (a (Fin.last T))).1
      (hx (Fin.last T) (a (Fin.last T))).2
    have hest : exp3Est γ (T + 1) (history x a) = fun j ↦ S j +
        if j = a (Fin.last T) then
          x (Fin.last T) (a (Fin.last T)) / exp3Prob γ S j
        else 0 := rfl
    have hsum : ∑ j, (S j + if j = a (Fin.last T) then
          x (Fin.last T) (a (Fin.last T)) / exp3Prob γ S j else 0) =
        ∑ j, S j + x (Fin.last T) (a (Fin.last T)) / exp3Prob γ S (a (Fin.last T)) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have hT : ∑ t : Fin (T + 1), x t (a t) =
        ∑ t : Fin T, Fin.init x t (Fin.init a t) + x (Fin.last T) (a (Fin.last T)) :=
      Fin.sum_univ_castSucc _
    rw [hest, hsum, hT]
    linarith

/- The weak-regret bound of Exp3 for one value of `γ`, on a table with rewards in `[0, 1]`. -/
theorem regret_exp3_le_of_mem [NeZero k] (γ : Set.Ioc (0 : ℝ) 1) {T : ℕ}
    (x : Fin T → Fin k → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3 γ) x ≤ (Real.exp 1 - 1) * γ * univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) +
      k * Real.log k / γ := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hγ0 : (0 : ℝ) < γ := γ.2.1
  have hγ1 : (γ : ℝ) ≤ 1 := γ.2.2
  set η : ℝ := γ / k with hη
  have hη0 : 0 < η := div_pos hγ0 hk
  set G := univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) with hG
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i ↦ ∑ t, x t i)
  set P := actionLaw (exp3 γ) x with hP
  set E := P.expect (fun a ↦ ∑ t, x t (a t)) with hE
  -- the pointwise bound, with the logarithm of the total weight bounded below by arm `j`
  have hpt : ∀ a : Fin T → Fin k,
      (1 - (γ : ℝ)) * η * exp3Est γ T (history x a) j + (-(1 - (γ : ℝ)) * Real.log k) ≤
        η * ∑ t, x t (a t) + (Real.exp 1 - 2) * η ^ 2 * ∑ i, exp3Est γ T (history x a) i := by
    intro a
    have hpot := exp3_potential γ x hx a
    have hlog : η * exp3Est γ T (history x a) j ≤
        Real.log (∑ i, Real.exp (η * exp3Est γ T (history x a) i)) := by
      rw [← Real.log_exp (η * _)]
      exact Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun i ↦ Real.exp (η * exp3Est γ T (history x a) i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j))
    have : (1 - (γ : ℝ)) * (η * exp3Est γ T (history x a) j - Real.log k) ≤
        (1 - (γ : ℝ)) * (Real.log (∑ i, Real.exp (η * exp3Est γ T (history x a) i)) -
          Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- take expectations
  have hexp := PMF.expect_le_expect (p := P) hpt
  have hl : P.expect (fun a ↦ (1 - (γ : ℝ)) * η * exp3Est γ T (history x a) j +
      (-(1 - (γ : ℝ)) * Real.log k)) = (1 - (γ : ℝ)) * η * G + (-(1 - (γ : ℝ)) * Real.log k) := by
    rw [expect_add_const, PMF.expect_const_mul, expect_exp3Est, ← hj]
  have hr : P.expect (fun a ↦ η * ∑ t, x t (a t) +
      (Real.exp 1 - 2) * η ^ 2 * ∑ i, exp3Est γ T (history x a) i) =
      η * E + (Real.exp 1 - 2) * η ^ 2 * ∑ i, ∑ t, x t i := by
    have : (fun a : Fin T → Fin k ↦ η * ∑ t, x t (a t) +
        (Real.exp 1 - 2) * η ^ 2 * ∑ i, exp3Est γ T (history x a) i) =
        (fun a ↦ η * ∑ t, x t (a t)) +
          fun a ↦ (Real.exp 1 - 2) * η ^ 2 * ∑ i, exp3Est γ T (history x a) i := rfl
    rw [this, PMF.expect_add, PMF.expect_const_mul, PMF.expect_const_mul,
      PMF.expect_sum (f := fun i a ↦ exp3Est γ T (history x a) i)]
    exact congrArg (η * E + ·) (congrArg ((Real.exp 1 - 2) * η ^ 2 * ·)
      (Finset.sum_congr rfl fun i _ ↦ expect_exp3Est γ x i))
  rw [hl, hr] at hexp
  -- the sum of the arms' cumulative rewards is at most `k G`
  have hsumG : ∑ i, ∑ t, x t i ≤ k * G :=
    calc ∑ i, ∑ t, x t i ≤ ∑ _i : Fin k, G :=
          Finset.sum_le_sum fun i _ ↦ le_sup' (fun i ↦ ∑ t, x t i) (Finset.mem_univ i)
      _ = k * G := by simp
  have he2 : 0 ≤ Real.exp 1 - 2 := by linarith [two_lt_exp_one]
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1
  have h2 : (Real.exp 1 - 2) * η ^ 2 * ∑ i, ∑ t, x t i ≤ (Real.exp 1 - 2) * η ^ 2 * (k * G) :=
    mul_le_mul_of_nonneg_left hsumG (by positivity)
  -- multiply by `k / γ`
  have key : (1 - (γ : ℝ)) * G - (1 - (γ : ℝ)) * (k * Real.log k / γ) ≤
      E + (Real.exp 1 - 2) * γ * G := by
    have h3 : (1 - (γ : ℝ)) * η * G + (-(1 - (γ : ℝ)) * Real.log k) ≤
        η * E + (Real.exp 1 - 2) * η ^ 2 * (k * G) := hexp.trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (div_pos hk hγ0).le
    rw [hη] at h4
    have e1 : (k : ℝ) / γ * ((1 - (γ : ℝ)) * (γ / k) * G + (-(1 - (γ : ℝ)) * Real.log k)) =
        (1 - (γ : ℝ)) * G - (1 - (γ : ℝ)) * (k * Real.log k / γ) := by
      field_simp
      ring
    have e2 : (k : ℝ) / γ * (γ / k * E + (Real.exp 1 - 2) * (γ / k) ^ 2 * (k * G)) =
        E + (Real.exp 1 - 2) * γ * G := by
      field_simp
    rw [e1, e2] at h4
    exact h4
  have hc : 0 ≤ k * Real.log k / γ := div_nonneg (mul_nonneg hk.le hlogk) hγ0.le
  have : regret (exp3 γ) x = G - E := rfl
  rw [this]
  nlinarith

/- With one arm, every policy has zero regret. -/
theorem regret_fin_one {T : ℕ} (π : Policy 1) (x : Fin T → Fin 1 → ℝ) : regret π x = 0 := by
  have hG : univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) = ∑ t, x t 0 :=
    le_antisymm (sup'_le _ _ fun i _ ↦ by rw [Subsingleton.elim i 0])
      (le_sup' (fun i ↦ ∑ t, x t i) (mem_univ 0))
  have hE : (fun a : Fin T → Fin 1 ↦ ∑ t, x t (a t)) = fun _ ↦ ∑ t, x t 0 :=
    funext fun a ↦ Finset.sum_congr rfl fun t _ ↦ by rw [Subsingleton.elim (a t) 0]
  rw [regret, hG, hE, PMF.expect_const, sub_self]

/- Over zero rounds, every policy has zero regret. -/
theorem regret_fin_zero [NeZero k] (π : Policy k) (x : Fin 0 → Fin k → ℝ) : regret π x = 0 := by
  simp [regret, PMF.expect_const]

/- On a table with rewards in `[0, 1]`, the regret of every policy is at most the number of
rounds. -/
theorem regret_le_horizon [NeZero k] {T : ℕ} (π : Policy k) (x : Fin T → Fin k → ℝ)
    (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) : regret π x ≤ T := by
  have hE : 0 ≤ (actionLaw π x).expect (fun a ↦ ∑ t, x t (a t)) :=
    PMF.expect_nonneg fun a ↦ Finset.sum_nonneg fun t _ ↦ (hx t (a t)).1
  have hG : univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) ≤ T :=
    sup'_le _ _ fun i _ ↦ (Finset.sum_le_sum fun t _ ↦ (hx t i).2).trans (by simp)
  rw [regret]
  linarith

/-- **Exp3 with uniform mixing: weak regret.** Consider `k ≥ 1` arms, a horizon `T` and a reward
table `x = (x_{t,a})` with every reward in `[0, 1]`, fixed in advance by an oblivious adversary,
and let `G_max = max_a ∑_{t<T} x_{t,a}`. Exp3 with mixing parameter `γ ∈ (0, 1]` (the policy
`exp3 γ`) keeps weights `w_t(a)`, starting from `w_0(a) = 1`; in round `t` it plays the arm `I_t`
drawn from `p_t(a) = (1 - γ) w_t(a) / ∑_b w_t(b) + γ / k`, observes the reward `x_{t,I_t}` of that
arm only, forms the importance-weighted estimate `ĝ_t(a) = x_{t,I_t} 1[a = I_t] / p_t(I_t)` and
updates `w_{t+1}(a) = w_t(a) exp(γ ĝ_t(a) / k)`. Then:
* for every `γ ∈ (0, 1]` and every such table, the weak regret satisfies
  `G_max - 𝔼[∑_{t<T} x_{t,I_t}] ≤ (e - 1) γ G_max + k ln k / γ`;
* there is a `γ ∈ (0, 1]`, depending only on `k` and `T`, such that on every such table the weak
  regret is at most `2 √((e - 1) T k ln k)`.

The expectation is under the action law of Exp3 on the table (`actionLaw`), and the weak regret is
`regret (exp3 γ) x`. In Lean the weights are `w_t(a) = exp (γ / k * S_t(a))`, where
`S_t = ∑_{s<t} ĝ_s` are the estimated cumulative rewards (`exp3Est`), which is the same rule.
Rounds and arms are counted from `0`. -/
theorem regret_exp3_le [NeZero k] (T : ℕ) :
    (∀ (γ : Set.Ioc (0 : ℝ) 1) (x : Fin T → Fin k → ℝ), (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      regret (exp3 γ) x ≤
        (Real.exp 1 - 1) * γ * univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) +
          k * Real.log k / γ) ∧
    ∃ γ : Set.Ioc (0 : ℝ) 1, ∀ x : Fin T → Fin k → ℝ, (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      regret (exp3 γ) x ≤ 2 * Real.sqrt ((Real.exp 1 - 1) * T * k * Real.log k) := by
  refine ⟨fun γ x hx ↦ regret_exp3_le_of_mem γ x hx, ?_⟩
  have hone : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  by_cases h : k = 1 ∨ T = 0
  · refine ⟨⟨1, hone⟩, fun x _ ↦ ?_⟩
    have h0 : regret (exp3 ⟨1, hone⟩) x = 0 := by
      rcases h with rfl | rfl
      · exact regret_fin_one _ x
      · exact regret_fin_zero _ x
    rw [h0]
    positivity
  · obtain ⟨hk1, hT⟩ := not_or.1 h
    have hk2 : (2 : ℝ) ≤ k := by
      have : 2 ≤ k := by have := NeZero.ne k; omega
      exact_mod_cast this
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hT
    have he1 : 1 < Real.exp 1 - 1 := by linarith [two_lt_exp_one]
    set c : ℝ := k * Real.log k with hc
    have hc0 : 0 < c := mul_pos (by linarith) (Real.log_pos (by linarith))
    set d : ℝ := (Real.exp 1 - 1) * T with hd
    have hd0 : 0 < d := mul_pos (by linarith) (by linarith)
    have hdc : (Real.exp 1 - 1) * T * k * Real.log k = d * c := by rw [hc, hd]; ring
    set s := Real.sqrt (c / d) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos hc0 hd0)
    have hss : s ^ 2 = c / d := Real.sq_sqrt (div_pos hc0 hd0).le
    by_cases hs1 : s ≤ 1
    · refine ⟨⟨s, hs0, hs1⟩, fun x hx ↦ ?_⟩
      have hbound := regret_exp3_le_of_mem ⟨s, hs0, hs1⟩ x hx
      have hG : univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) ≤ T :=
        sup'_le _ _ fun i _ ↦ (Finset.sum_le_sum fun t _ ↦ (hx t i).2).trans (by simp)
      have hsq : Real.sqrt (d * c) = d * s := by
        rw [show d * c = (d * s) ^ 2 by rw [mul_pow, hss]; field_simp]
        exact Real.sqrt_sq (by positivity)
      have hcs : c / s = d * s := by
        rw [div_eq_iff hs0.ne']
        have : c = d * s ^ 2 := by rw [hss]; field_simp
        rw [this]
        ring
      rw [hdc, hsq]
      calc regret (exp3 ⟨s, hs0, hs1⟩) x
          ≤ (Real.exp 1 - 1) * s * univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) + c / s :=
            hbound
        _ ≤ (Real.exp 1 - 1) * s * T + c / s := by
            have : 0 ≤ (Real.exp 1 - 1) * s := by positivity
            nlinarith
        _ = 2 * (d * s) := by rw [hcs, hd]; ring
    · replace hs1 : 1 < s := lt_of_not_ge hs1
      refine ⟨⟨1, hone⟩, fun x hx ↦ (regret_le_horizon _ x hx).trans ?_⟩
      have hcd : d < c := by
        have : 1 < c / d := by
          have := (Real.lt_sqrt zero_le_one).1 hs1
          linarith
        rwa [lt_div_iff₀ hd0, one_mul] at this
      rw [hdc]
      have hT2 : (T / 2 : ℝ) ≤ Real.sqrt (d * c) := by
        rw [Real.le_sqrt (by positivity) (mul_pos hd0 hc0).le]
        have h1 : (T / 2 : ℝ) ^ 2 ≤ d ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by rw [hd]; nlinarith) 2
        nlinarith
      linarith

end Cslib.MachineLearning.Bandit.Adversarial
