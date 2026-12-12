/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.GameTheory.OptimisticHedgeFixedPoint
public import MathlibExt.GameTheory.Regret
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Group.ForwardDiff
import MathlibExt.Analysis.FiniteDifferenceChainRule
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Higher-order smoothness of Optimistic Hedge in games

Let all `m` players of a finite game with losses in `[0, 1]` run Optimistic Hedge
(`optimisticHedgeRun`) for `T` rounds with step size `0 < η ≤ c / (m (log₂ T + 3))`. Then their
loss sequences vary like analytic functions of time on a scale of `1/(m η)`: the order-`h` forward
differences of each player's loss vectors are at most `(C m η)ʰ (h + 1)^{C (h + 1)}` for every
order `h ≤ log₂ T` and every round `t` with `h ≤ t ≤ T - h`
(`abs_fwdDiff_iter_optimisticHedge_loss_le`). The constants `c = 1/400` and `C = 1200` work.

## Implementation notes

* `optimisticHedgeRun` follows the update rule of the page "Optimistic Hedge in a repeated
  normal-form game", with `MathlibExt.GameTheory.CorrelatedEquilibrium.pureCost` and
  `MathlibExt.GameTheory.OptimisticHedge.expWeight`. The page's definition,
  `MathlibExt.GameTheory.OptimisticHedge.optimisticHedge`, is the run together with the
  properties it states, at the end of this module.
* The proof is the upwards induction of Daskalakis, Fishelson and Golowich (Lemma 4.4 and Claim
  B.9), with one-variable power series in place of their multivariate Taylor expansions. Restarting
  the run at round `t`, the ratio of player `j`'s strategy in round `t + τ` to that of round `t` is
  `1/(1 + U(τ))` with `U(τ) = ∑_c x(c) (exp (w_c(τ)) - 1)`, where `w_c` is `-η` times a difference
  of cumulative losses. The exponential and `1/(1 + y)` have explicit power series, so
  `MathlibExt.Analysis.FiniteDifferenceChainRule.abs_fwdDiff_iter_comp_le` applies twice, and
  `MathlibExt.Analysis.FiniteDifferenceChainRule.abs_fwdDiff_iter_prod_le` bounds the product over
  the other players. The inputs `w_c` have finite differences bounded by those of the losses of
  lower orders, which closes the induction.
* The restart uses the loss vectors of round `t - 1`, and the induction uses order `h - j` at
  rounds `t - j`. Since `ℓ⁰ = 0` is not the loss of a played round, the range is `h ≤ t`.

## References

* C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General
  Games*, NeurIPS 2021; numbering of arXiv:2108.06924v2 (the version read), Section 2, Lemmas 4.4
  and 4.5 and Claim B.9.
-/

@[expose] public section

namespace MathlibExt.GameTheory.OptimisticHedgeSmoothness

open Finset Real MathlibExt.Analysis.FiniteDifferenceChainRule
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost othersWeight)
open MathlibExt.GameTheory.OptimisticHedge (expWeight expWeight_const)

variable {m : ℕ} {n : Fin m → ℕ}

/-- **Joint strategy and loss recursion for Optimistic Hedge.** Index players by $0\le i<m$ and
player $i$'s actions by $0\le a<n_i$. Let $u_i(s)$ be player $i$'s real loss at pure profile $s$
and let $\eta$ be real. State $t$ stores $(x^{t+1},\ell^t)$, with initial weights
$x_i^1(a)=1/n_i$ and initial losses $\ell_i^0(a)=0$. For each round $t\ge1$, set
$\ell_i^t(a)=\sum_{s:s_i=a}u_i(s)\prod_{j\ne i}x_j^t(s_j)$ using `pureCost`.
Apply `expWeight` to $x_i^t$ with scores $-\eta(2\ell_i^t(a)-\ell_i^{t-1}(a))$ to obtain
$x_i^{t+1}$. When all action sets are nonempty, the weights are mixed strategies and the losses
are expected losses against the opponents' independent play.

Source: the update of Daskalakis, Fishelson and Golowich, *Near-Optimal No-Regret Learning in
General Games*, NeurIPS 2021, arXiv:2108.06924v2, Section 2, Eq. (1). This recursion allows any
real losses and step size, rather than restricting losses to $[0,1]$ and taking $\eta>0$. -/
noncomputable def optimisticHedgeRun (u : Fin m → (∀ j, Fin (n j)) → ℝ) (η : ℝ) :
    ℕ → (∀ i, Fin (n i) → ℝ) × (∀ i, Fin (n i) → ℝ)
  | 0 => (fun i _ => 1 / (n i : ℝ), fun _ _ => 0)
  | t + 1 =>
    ((fun i => expWeight ((optimisticHedgeRun u η t).1 i) fun a =>
        -η * (2 * pureCost u (optimisticHedgeRun u η t).1 i a -
          (optimisticHedgeRun u η t).2 i a)),
      pureCost u (optimisticHedgeRun u η t).1)

section Basic

variable {d : ℕ}

private theorem expWeight_pos {p : Fin d → ℝ} (hp : ∀ a, 0 < p a) (g : Fin d → ℝ) (a : Fin d) :
    0 < expWeight p g a := by
  have : Nonempty (Fin d) := ⟨a⟩
  exact div_pos (mul_pos (hp a) (exp_pos _))
    (sum_pos (fun b _ => mul_pos (hp b) (exp_pos _)) univ_nonempty)

private theorem sum_expWeight [NeZero d] {p : Fin d → ℝ} (hp : ∀ a, 0 < p a) (g : Fin d → ℝ) :
    ∑ a, expWeight p g a = 1 := by
  have hZ : 0 < ∑ b, p b * exp (g b) :=
    sum_pos (fun b _ => mul_pos (hp b) (exp_pos _)) univ_nonempty
  simp only [expWeight, ← sum_div]
  exact div_self hZ.ne'

private theorem expWeight_expWeight {p : Fin d → ℝ} (hp : ∀ a, 0 < p a) (g h : Fin d → ℝ) :
    expWeight (expWeight p g) h = expWeight p fun a => g a + h a := by
  funext a
  have : Nonempty (Fin d) := ⟨a⟩
  have hZ : 0 < ∑ b, p b * exp (g b) :=
    sum_pos (fun b _ => mul_pos (hp b) (exp_pos _)) univ_nonempty
  have hZ' : 0 < ∑ b, p b * (exp (g b) * exp (h b)) :=
    sum_pos (fun b _ => mul_pos (hp b) (mul_pos (exp_pos _) (exp_pos _))) univ_nonempty
  have hden : ∑ b, p b * exp (g b) / (∑ c, p c * exp (g c)) * exp (h b) =
      (∑ b, p b * (exp (g b) * exp (h b))) / ∑ c, p c * exp (g c) := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun b _ => by ring
  simp only [expWeight, exp_add]
  rw [hden]
  field_simp

-- The ratio of a multiplicative-weights update to its prior.
private theorem expWeight_div {p : Fin d → ℝ} (hp : ∀ a, 0 < p a) (g : Fin d → ℝ) (a : Fin d) :
    expWeight p g a / p a = 1 / ∑ b, p b * exp (g b - g a) := by
  have : Nonempty (Fin d) := ⟨a⟩
  have hZ : 0 < ∑ b, p b * exp (g b) :=
    sum_pos (fun b _ => mul_pos (hp b) (exp_pos _)) univ_nonempty
  have e : ∑ b, p b * exp (g b - g a) = (∑ b, p b * exp (g b)) / exp (g a) := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun b _ => by rw [exp_sub]; ring
  rw [e, expWeight]
  have := (hp a).ne'
  field_simp

end Basic

variable {u : Fin m → (∀ j, Fin (n j)) → ℝ} {η : ℝ}

private theorem run_succ_fst (u : Fin m → (∀ j, Fin (n j)) → ℝ) (η : ℝ) (t : ℕ) (i : Fin m) :
    (optimisticHedgeRun u η (t + 1)).1 i = expWeight ((optimisticHedgeRun u η t).1 i) fun a =>
      -η * (2 * (optimisticHedgeRun u η (t + 1)).2 i a - (optimisticHedgeRun u η t).2 i a) :=
  rfl

private theorem run_succ_snd (u : Fin m → (∀ j, Fin (n j)) → ℝ) (η : ℝ) (t : ℕ) :
    (optimisticHedgeRun u η (t + 1)).2 = pureCost u (optimisticHedgeRun u η t).1 :=
  rfl

variable [∀ i, NeZero (n i)]

private theorem run_fst_pos (u : Fin m → (∀ j, Fin (n j)) → ℝ) (η : ℝ) :
    ∀ t i a, 0 < (optimisticHedgeRun u η t).1 i a
  | 0, i, a => by
    simp only [optimisticHedgeRun]
    exact div_pos one_pos (Nat.cast_pos.2 (NeZero.pos (n i)))
  | t + 1, i, a => by
    rw [run_succ_fst]
    exact expWeight_pos (run_fst_pos u η t i) _ a

private theorem sum_run_fst (u : Fin m → (∀ j, Fin (n j)) → ℝ) (η : ℝ) :
    ∀ t i, ∑ a, (optimisticHedgeRun u η t).1 i a = 1
  | 0, i => by
    simp only [optimisticHedgeRun, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne (n i))
    field_simp
  | t + 1, i => by
    rw [run_succ_fst]
    exact sum_expWeight (run_fst_pos u η t i) _

omit [∀ i, NeZero (n i)] in
-- The total weight of the profiles with a given action of player `i`.
private theorem sum_ite_prod_erase (x : ∀ j, Fin (n j) → ℝ) (hx : ∀ j, ∑ a, x j a = 1) (i : Fin m)
    (a : Fin (n i)) :
    ∑ s : (∀ j, Fin (n j)), (if s i = a then ∏ j ∈ univ.erase i, x j (s j) else 0) = 1 := by
  set w : ∀ j, Fin (n j) → ℝ := fun j b =>
    if h : j = i then (if (h ▸ b : Fin (n i)) = a then 1 else 0) else x j b
  have hprod : ∀ s : (∀ j, Fin (n j)), (if s i = a then ∏ j ∈ univ.erase i, x j (s j) else 0) =
      ∏ j, w j (s j) := by
    intro s
    rw [← mul_prod_erase univ (fun j => w j (s j)) (mem_univ i)]
    have hrest : ∏ j ∈ univ.erase i, w j (s j) = ∏ j ∈ univ.erase i, x j (s j) :=
      prod_congr rfl fun j hj => by simp [w, (mem_erase.1 hj).1]
    rw [hrest]
    simp only [w, dite_true]
    split_ifs <;> simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  refine prod_eq_one fun j _ => ?_
  by_cases h : j = i
  · subst h
    simp [w]
  · simp [w, h, hx j]

private theorem run_snd_mem (hu : ∀ i s, 0 ≤ u i s ∧ u i s ≤ 1) :
    ∀ t i a, 0 ≤ (optimisticHedgeRun u η t).2 i a ∧ (optimisticHedgeRun u η t).2 i a ≤ 1
  | 0, i, a => by simp [optimisticHedgeRun]
  | t + 1, i, a => by
    rw [run_succ_snd]
    have hpos := run_fst_pos u η t
    simp only [pureCost, othersWeight]
    refine ⟨sum_nonneg fun s _ => ?_, ?_⟩
    · split_ifs
      · exact mul_nonneg (prod_nonneg fun j _ => (hpos j _).le) (hu i s).1
      · exact le_rfl
    · calc ∑ s : (∀ j, Fin (n j)), (if s i = a then
            (∏ l ∈ univ.erase i, (optimisticHedgeRun u η t).1 l (s l)) * u i s else 0)
          ≤ ∑ s : (∀ j, Fin (n j)), (if s i = a then
              ∏ j ∈ univ.erase i, (optimisticHedgeRun u η t).1 j (s j) else 0) := by
            refine sum_le_sum fun s _ => ?_
            split_ifs
            · exact mul_le_of_le_one_right (prod_nonneg fun j _ => (hpos j _).le) (hu i s).2
            · exact le_rfl
        _ = 1 := sum_ite_prod_erase _ (sum_run_fst u η t) i a

/-! ### Restarting the run -/

-- The cumulative loss of player `j` since round `k + 1`, with the prediction of round `k + τ + 1`.
private noncomputable def cumLoss (u : Fin m → (∀ j, Fin (n j)) → ℝ) (η : ℝ) (k τ : ℕ) (j : Fin m)
    (a : Fin (n j)) : ℝ :=
  ∑ s ∈ range τ, (optimisticHedgeRun u η (k + 1 + s)).2 j a +
    (optimisticHedgeRun u η (k + τ)).2 j a - (optimisticHedgeRun u η k).2 j a

private theorem run_fst_restart (u : Fin m → (∀ j, Fin (n j)) → ℝ) (η : ℝ) (k : ℕ) :
    ∀ τ j, (optimisticHedgeRun u η (k + τ)).1 j =
      expWeight ((optimisticHedgeRun u η k).1 j) fun a => -η * cumLoss u η k τ j a
  | 0, j => by
    have : (fun a => -η * cumLoss u η k 0 j a) = fun _ => 0 := by
      funext a
      simp [cumLoss]
    rw [this, expWeight_const (sum_run_fst u η k j) (fun _ => rfl)]
    rfl
  | τ + 1, j => by
    rw [show k + (τ + 1) = k + τ + 1 by ring, run_succ_fst, run_fst_restart u η k τ j,
      expWeight_expWeight (run_fst_pos u η k j)]
    congr 1
    funext a
    simp only [cumLoss, sum_range_succ, show k + 1 + τ = k + τ + 1 by ring,
      show k + (τ + 1) = k + τ + 1 by ring]
    ring

private theorem run_fst_restart_div (u : Fin m → (∀ j, Fin (n j)) → ℝ) (η : ℝ) (k τ : ℕ) (j : Fin m)
    (b : Fin (n j)) :
    (optimisticHedgeRun u η (k + τ)).1 j b / (optimisticHedgeRun u η k).1 j b =
      1 / (1 + ∑ c, (optimisticHedgeRun u η k).1 j c *
        (exp (-η * cumLoss u η k τ j c - -η * cumLoss u η k τ j b) - 1)) := by
  rw [run_fst_restart, expWeight_div (run_fst_pos u η k j)]
  congr 1
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_run_fst u η k j]
  ring

/-! ### Linearity of finite differences -/

private theorem fwdDiff_iter_sum_mul {β : Type*} (S : Finset β) (c : β → ℝ) (G : β → ℕ → ℝ)
    (q t : ℕ) :
    (fwdDiff 1)^[q] (fun τ => ∑ s ∈ S, c s * G s τ) t =
      ∑ s ∈ S, c s * (fwdDiff 1)^[q] (G s) t := by
  simp only [fwdDiff_iter_eq_sum_shift, smul_eq_mul, zsmul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => by ring

private theorem fwdDiff_iter_add_const (f : ℕ → ℝ) (c : ℝ) {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    (fwdDiff 1)^[q] (fun τ => f τ + c) t = (fwdDiff 1)^[q] f t := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have h : (fun τ => f τ + c) = f + fun _ => c := rfl
  have h0 : (fwdDiff 1 f + fun _ : ℕ => (0 : ℝ)) = fwdDiff 1 f := by
    funext τ
    simp
  rw [h, Function.iterate_succ_apply, Function.iterate_succ_apply, fwdDiff_add, fwdDiff_const,
    h0]

/-! ### The chain-rule stages -/

-- Finite differences on the window `0, …, h` decaying like `ε aʲ j^{B j}`.
private def WindowBound (ε a : ℝ) (B h : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ j s, j + s ≤ h → |(fwdDiff 1)^[j] v s| ≤ ε * (a ^ j * (j : ℝ) ^ (B * j))

private theorem windowBound_exp {ε a : ℝ} {B h : ℕ} (hB : 3 ≤ B) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hε6 : ε ≤ 1 / 6) {w : ℕ → ℝ} (hw : WindowBound ε a B h w) :
    WindowBound (6 * ε) a B h fun τ => exp (w τ) - 1 := by
  intro j s hjs
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    have h1 : |w s| ≤ ε := by simpa using hw 0 s hjs
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_zero, mul_one]
    calc |exp (w s) - 1| ≤ 2 * |w s| := Real.abs_exp_sub_one_le (by linarith)
      _ ≤ 6 * ε := by linarith [abs_nonneg (w s)]
  · have e : (fun τ => exp (w τ) - 1) = fun τ => exp (w τ) + -1 := by
      funext τ
      ring
    rw [e, fwdDiff_iter_add_const _ _ h0]
    have := abs_fwdDiff_iter_comp_le (c := fun k => 1 / (k.factorial : ℝ)) (f := exp)
      (ρ := ε) (Q := 1) (R := 1) (ε := ε) (a := a) (B := B) (n := j) (t := s) hB ha
      zero_le_one hε le_rfl (by linarith)
      (fun k => by
        rw [one_pow, mul_one, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos k)) (by positivity))
      (fun y _ => by
        have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
        rw [← Real.exp_eq_exp_ℝ] at this
        convert this using 1
        funext k
        ring)
      h0 (fun j' s' hj' => by simpa [add_assoc] using hw j' (s + s') (by omega))
    simpa using this

private theorem windowBound_inv {ε a : ℝ} {B h : ℕ} (hB : 3 ≤ B) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hε6 : ε ≤ 1 / 6) {v : ℕ → ℝ} (hv : WindowBound ε a B h v) :
    (∀ s, s ≤ h → |1 / (1 + v s)| ≤ 1 + 2 * ε) ∧
      ∀ j s, 1 ≤ j → j + s ≤ h →
        |(fwdDiff 1)^[j] (fun τ => 1 / (1 + v τ)) s| ≤ 6 * ε * (a ^ j * (j : ℝ) ^ (B * j)) := by
  refine ⟨fun s hs => ?_, fun j s hj hjs => ?_⟩
  · have h1 : |v s| ≤ ε := by simpa using hv 0 s (by omega)
    have hlo : 1 - ε ≤ 1 + v s := by linarith [neg_abs_le (v s)]
    have hpos : 0 < 1 + v s := by linarith
    rw [abs_of_pos (by positivity), div_le_iff₀ hpos]
    nlinarith [le_abs_self (v s)]
  · have := abs_fwdDiff_iter_comp_le (c := fun k => (-1 : ℝ) ^ k) (f := fun y => 1 / (1 + y))
      (ρ := 1 / 2) (Q := 1) (R := 1) (ε := ε) (a := a) (B := B) (n := j) (t := s) hB ha
      zero_le_one hε (by linarith) (by linarith)
      (fun k => by simp)
      (fun y hy => by
        have hy1 : ‖-y‖ < 1 := by rw [norm_neg, Real.norm_eq_abs]; linarith
        have := hasSum_geometric_of_norm_lt_one hy1
        convert this using 1
        · funext k
          exact (neg_pow y k).symm
        · rw [sub_neg_eq_add, one_div, add_comm])
      hj (fun j' s' hj' => by simpa [add_assoc] using hv j' (s + s') (by omega))
    simpa using this

/-! ### The induction -/

private theorem abs_cumLoss_le (hu : ∀ i s, 0 ≤ u i s ∧ u i s ≤ 1) (k τ : ℕ) (j : Fin m)
    (a : Fin (n j)) :
    |cumLoss u η k τ j a| ≤ τ + 1 := by
  have hs : ∑ s ∈ range τ, (optimisticHedgeRun u η (k + 1 + s)).2 j a ≤ τ := by
    calc ∑ s ∈ range τ, (optimisticHedgeRun u η (k + 1 + s)).2 j a ≤ ∑ _s ∈ range τ, (1 : ℝ) :=
          sum_le_sum fun s _ => (run_snd_mem hu _ j a).2
      _ = τ := by simp
  have hs0 : 0 ≤ ∑ s ∈ range τ, (optimisticHedgeRun u η (k + 1 + s)).2 j a :=
    sum_nonneg fun s _ => (run_snd_mem hu _ j a).1
  have h1 := run_snd_mem (η := η) hu (k + τ) j a
  have h2 := run_snd_mem (η := η) hu k j a
  rw [abs_le]
  constructor <;> simp only [cumLoss] <;> linarith

omit [∀ i, NeZero (n i)] in
private theorem fwdDiff_cumLoss (k : ℕ) (j : Fin m) (a : Fin (n j)) :
    fwdDiff 1 (fun τ => cumLoss u η k τ j a) = fun τ =>
      2 * (optimisticHedgeRun u η (k + 1 + τ)).2 j a - (optimisticHedgeRun u η (k + τ)).2 j a := by
  funext τ
  simp only [fwdDiff, cumLoss, sum_range_succ, show k + (τ + 1) = k + 1 + τ by ring]
  ring

private theorem fwdDiff_iter_two_sub (f : ℕ → ℝ) (q k τ : ℕ) :
    (fwdDiff 1)^[q] (fun τ => 2 * f (k + 1 + τ) - f (k + τ)) τ =
      2 * (fwdDiff 1)^[q] f (k + 1 + τ) - (fwdDiff 1)^[q] f (k + τ) := by
  simp only [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, mul_sum, ← sum_sub_distrib, smul_eq_mul,
    mul_one]
  refine sum_congr rfl fun r _ => ?_
  rw [show k + 1 + (τ + r) = k + 1 + τ + r by ring, show k + (τ + r) = k + τ + r by ring]
  ring

-- One step of the induction on the order of the finite difference.
private theorem step (hu : ∀ i s, 0 ≤ u i s ∧ u i s ≤ 1) {T h : ℕ} {α : ℝ} (hα : 0 < α)
    (hη : 0 < η)
    (hε : (m : ℝ) * (2 * η * (h + 1) + 6 * η / α) ≤ 1 / 100)
    (ih : ∀ h' < h, ∀ t, h' ≤ t → t + h' ≤ T → ∀ j (a : Fin (n j)),
      |(fwdDiff 1)^[h'] (fun τ => (optimisticHedgeRun u η τ).2 j a) t| ≤
        α ^ h' * ((h' + 1 : ℕ) : ℝ) ^ (3 * (h' + 1)))
    (hh : 1 ≤ h) {t : ℕ} (ht : h ≤ t) (htT : t + h ≤ T) (i : Fin m) (a : Fin (n i)) :
    |(fwdDiff 1)^[h] (fun τ => (optimisticHedgeRun u η τ).2 i a) t| ≤
      α ^ h * ((h + 1 : ℕ) : ℝ) ^ (3 * (h + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos i
  set ε₁ : ℝ := 2 * η * (h + 1) + 6 * η / α with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hε₁m : (m : ℝ) * ε₁ ≤ 1 / 100 := hε
  have hε₁s : ε₁ ≤ 1 / 100 := by nlinarith
  set x := (optimisticHedgeRun u η k).1
  have hx := run_fst_pos u η k
  -- the weights' exponents
  have hw : ∀ j (c b : Fin (n j)), WindowBound ε₁ α 3 h fun τ =>
      -η * cumLoss u η k τ j c - -η * cumLoss u η k τ j b := by
    intro j c b j' s hjs
    rcases Nat.eq_zero_or_pos j' with h0 | h0
    · subst h0
      have h1 := abs_cumLoss_le (η := η) hu k s j c
      have h2 := abs_cumLoss_le (η := η) hu k s j b
      have hs : (s : ℝ) ≤ h := by exact_mod_cast (show s ≤ h by omega)
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_zero, mul_one]
      calc |-η * cumLoss u η k s j c - -η * cumLoss u η k s j b|
          = η * |cumLoss u η k s j c - cumLoss u η k s j b| := by
            rw [show -η * cumLoss u η k s j c - -η * cumLoss u η k s j b =
              -η * (cumLoss u η k s j c - cumLoss u η k s j b) by ring, abs_mul, abs_neg,
              abs_of_pos hη]
        _ ≤ η * (2 * (h + 1)) := by
            gcongr
            calc |cumLoss u η k s j c - cumLoss u η k s j b|
                ≤ |cumLoss u η k s j c| + |cumLoss u η k s j b| := abs_sub _ _
              _ ≤ 2 * (h + 1) := by linarith
        _ ≤ ε₁ := by
            have h6pos : 0 ≤ 6 * η / α := by positivity
            rw [hε₁]
            nlinarith [h6pos]
    · obtain ⟨m', rfl⟩ : ∃ m', j' = m' + 1 := ⟨j' - 1, by omega⟩
      have hlin : (fwdDiff 1)^[m' + 1] (fun τ =>
          -η * cumLoss u η k τ j c - -η * cumLoss u η k τ j b) s =
          -η * ((fwdDiff 1)^[m' + 1] (fun τ => cumLoss u η k τ j c) s -
            (fwdDiff 1)^[m' + 1] (fun τ => cumLoss u η k τ j b) s) := by
        simp only [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun r _ => by ring
      have hcum : ∀ c' : Fin (n j), |(fwdDiff 1)^[m' + 1] (fun τ => cumLoss u η k τ j c') s| ≤
          3 * (α ^ m' * ((m' + 1 : ℕ) : ℝ) ^ (3 * (m' + 1))) := by
        intro c'
        rw [Function.iterate_succ_apply, fwdDiff_cumLoss,
          fwdDiff_iter_two_sub (fun τ => (optimisticHedgeRun u η τ).2 j c')]
        have i1 := ih m' (by omega) (k + 1 + s) (by omega) (by omega) j c'
        have i2 := ih m' (by omega) (k + s) (by omega) (by omega) j c'
        calc |2 * (fwdDiff 1)^[m'] (fun τ => (optimisticHedgeRun u η τ).2 j c') (k + 1 + s) -
              (fwdDiff 1)^[m'] (fun τ => (optimisticHedgeRun u η τ).2 j c') (k + s)|
            ≤ 2 * |(fwdDiff 1)^[m'] (fun τ => (optimisticHedgeRun u η τ).2 j c') (k + 1 + s)| +
                |(fwdDiff 1)^[m'] (fun τ => (optimisticHedgeRun u η τ).2 j c') (k + s)| := by
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_two]
          _ ≤ _ := by linarith
      rw [hlin, abs_mul, abs_neg, abs_of_pos hη]
      set P : ℝ := ((m' + 1 : ℕ) : ℝ) ^ (3 * (m' + 1))
      have hP : 0 ≤ P := by positivity
      have hd : |(fwdDiff 1)^[m' + 1] (fun τ => cumLoss u η k τ j c) s -
          (fwdDiff 1)^[m' + 1] (fun τ => cumLoss u η k τ j b) s| ≤ 6 * (α ^ m' * P) :=
        (abs_sub _ _).trans (by linarith [hcum c, hcum b])
      have h6 : 6 * η / α ≤ ε₁ := by
        rw [hε₁]
        have : 0 ≤ 2 * η * ((h : ℝ) + 1) := by positivity
        linarith
      calc η * |(fwdDiff 1)^[m' + 1] (fun τ => cumLoss u η k τ j c) s -
            (fwdDiff 1)^[m' + 1] (fun τ => cumLoss u η k τ j b) s|
          ≤ η * (6 * (α ^ m' * P)) := mul_le_mul_of_nonneg_left hd hη.le
        _ = 6 * η / α * (α ^ (m' + 1) * P) := by
            rw [pow_succ]
            field_simp
        _ ≤ ε₁ * (α ^ (m' + 1) * P) := mul_le_mul_of_nonneg_right h6 (by positivity)
  -- the ratios of the strategies to those of round `k + 1`
  set U : ∀ j, Fin (n j) → ℕ → ℝ := fun j b τ => ∑ c, x j c *
    (exp (-η * cumLoss u η k τ j c - -η * cumLoss u η k τ j b) - 1)
  have hU : ∀ j (b : Fin (n j)), WindowBound (6 * ε₁) α 3 h (U j b) := by
    intro j b j' s hjs
    have he := fun c => windowBound_exp le_rfl hα.le hε₁0 (by linarith) (hw j c b) j' s hjs
    simp only [U]
    rw [fwdDiff_iter_sum_mul]
    calc |∑ c, x j c * (fwdDiff 1)^[j'] (fun τ =>
          exp (-η * cumLoss u η k τ j c - -η * cumLoss u η k τ j b) - 1) s|
        ≤ ∑ c, x j c * (6 * ε₁ * (α ^ j' * (j' : ℝ) ^ (3 * j'))) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
          rw [abs_mul, abs_of_pos (hx j c)]
          exact mul_le_mul_of_nonneg_left (he c) (hx j c).le
      _ = 6 * ε₁ * (α ^ j' * (j' : ℝ) ^ (3 * j')) := by
          rw [← sum_mul, sum_run_fst u η k j, one_mul]
  have hF := fun j (b : Fin (n j)) =>
    windowBound_inv le_rfl hα.le (by positivity) (by linarith) (hU j b)
  have hratio : ∀ j (b : Fin (n j)) τ, (optimisticHedgeRun u η (k + τ)).1 j b / x j b =
      1 / (1 + U j b τ) := fun j b τ => run_fst_restart_div u η k τ j b
  -- the products over the other players
  set S := univ.erase i
  have hS : (S.card : ℝ) ≤ m := by
    have : S.card ≤ m := card_erase_le.trans (by rw [card_univ, Fintype.card_fin])
    exact_mod_cast this
  set G : (∀ j, Fin (n j)) → ℕ → ℝ := fun s τ =>
    ∏ j ∈ S, (optimisticHedgeRun u η (k + τ)).1 j (s j) / x j (s j)
  have hG : ∀ s, |(fwdDiff 1)^[h] (G s) 0| ≤
      (1 + 84 * ε₁) ^ S.card * (α ^ h * (h : ℝ) ^ (3 * h)) := by
    intro s
    set e := S.equivFin
    have hre : G s = fun τ => ∏ r : Fin S.card, (fun j τ =>
        (optimisticHedgeRun u η (k + τ)).1 j (s j) / x j (s j)) (e.symm r) τ := by
      funext τ
      change ∏ j ∈ S, (optimisticHedgeRun u η (k + τ)).1 j (s j) / x j (s j) = _
      rw [← prod_coe_sort S]
      exact Fintype.prod_equiv e _ _ fun y => by rw [Equiv.symm_apply_apply]
    rw [hre]
    have hb := abs_fwdDiff_iter_prod_le (k := S.card) (n := h) (t := 0) le_rfl hα.le
      (fun r τ => (optimisticHedgeRun u η (k + τ)).1 (e.symm r : Fin m) (s (e.symm r)) /
        x (e.symm r) (s (e.symm r)))
      (β := fun _ => 1 + 2 * (6 * ε₁)) (ε := fun _ => 6 * (6 * ε₁)) (fun _ => by positivity)
      (fun r s' hs' => by
        rw [zero_add, hratio]
        exact (hF _ _).1 s' hs')
      (fun r j' s' hj' hjs' => by
        have hfun : (fun τ => (optimisticHedgeRun u η (k + τ)).1 (e.symm r : Fin m)
            (s (e.symm r)) / x (e.symm r) (s (e.symm r))) =
            fun τ => 1 / (1 + U (e.symm r) (s (e.symm r)) τ) := by
          funext τ
          exact hratio _ _ τ
        rw [hfun, zero_add]
        exact (hF _ _).2 j' s' hj' hjs')
    simp only [prod_const, card_univ, Fintype.card_fin,
      show 1 + 2 * (6 * ε₁) + 2 * (6 * (6 * ε₁)) = 1 + 84 * ε₁ by ring] at hb
    exact hb
  -- player `i`'s losses in terms of the products
  have hloss : (fun τ => (optimisticHedgeRun u η (τ + (k + 1))).2 i a) = fun τ =>
      ∑ s : (∀ j, Fin (n j)), (if s i = a then u i s * ∏ j ∈ S, x j (s j) else 0) * G s τ := by
    funext τ
    rw [show τ + (k + 1) = k + τ + 1 by ring, run_succ_snd, pureCost]
    refine sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [G, othersWeight, S]
      rw [mul_comm _ (u i s), mul_assoc, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hx j (s j)).ne').symm
    · simp
  have hshift : (fwdDiff 1)^[h] (fun τ => (optimisticHedgeRun u η τ).2 i a) (k + 1) =
      (fwdDiff 1)^[h] (fun τ => (optimisticHedgeRun u η (τ + (k + 1))).2 i a) 0 := by
    have := fwdDiff_iter_comp_add 1 (fun τ => (optimisticHedgeRun u η τ).2 i a) (k + 1) h 0
    rw [zero_add] at this
    exact this.symm
  -- assembling
  have hE : (1 + 84 * ε₁) ^ S.card ≤ 8 := by
    calc (1 + 84 * ε₁) ^ S.card ≤ (exp (84 * ε₁)) ^ S.card :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (84 * ε₁)]) _
      _ = exp (84 * ε₁ * (S.card : ℝ)) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ exp 1 := by
          gcongr
          have h1 : ε₁ * (S.card : ℝ) ≤ ε₁ * m := mul_le_mul_of_nonneg_left hS hε₁0
          have h2 : ε₁ * m = m * ε₁ := mul_comm _ _
          linarith
      _ ≤ 8 := by linarith [exp_one_lt_d9]
  rw [hshift, hloss, fwdDiff_iter_sum_mul]
  have hA : 0 ≤ α ^ h * (h : ℝ) ^ (3 * h) := by positivity
  calc |∑ s : (∀ j, Fin (n j)), (if s i = a then u i s * ∏ j ∈ S, x j (s j) else 0) *
        (fwdDiff 1)^[h] (G s) 0|
      ≤ ∑ s : (∀ j, Fin (n j)), (if s i = a then ∏ j ∈ S, x j (s j) else 0) *
          ((1 + 84 * ε₁) ^ S.card * (α ^ h * (h : ℝ) ^ (3 * h))) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
        rw [abs_mul]
        refine mul_le_mul ?_ (hG s) (abs_nonneg _) ?_
        · split_ifs
          · rw [abs_of_nonneg (mul_nonneg (hu i s).1 (prod_nonneg fun j _ => (hx j _).le))]
            exact mul_le_of_le_one_left (prod_nonneg fun j _ => (hx j _).le) (hu i s).2
          · simp
        · split_ifs
          · exact prod_nonneg fun j _ => (hx j _).le
          · exact le_rfl
    _ = (1 + 84 * ε₁) ^ S.card * (α ^ h * (h : ℝ) ^ (3 * h)) := by
        rw [← sum_mul, sum_ite_prod_erase _ (sum_run_fst u η k) i a, one_mul]
    _ ≤ 8 * (α ^ h * (h : ℝ) ^ (3 * h)) := mul_le_mul_of_nonneg_right hE hA
    _ ≤ α ^ h * ((h + 1 : ℕ) : ℝ) ^ (3 * (h + 1)) := by
        have h8 : (8 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) ^ 3 := by
          have : (2 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ h + 1 by omega)
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ ((h + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
        have hp : (h : ℝ) ^ (3 * h) ≤ ((h + 1 : ℕ) : ℝ) ^ (3 * h) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
        rw [show 3 * (h + 1) = 3 * h + 3 by ring, pow_add]
        have hα0 : 0 ≤ α ^ h := by positivity
        calc 8 * (α ^ h * (h : ℝ) ^ (3 * h)) ≤ 8 * (α ^ h * ((h + 1 : ℕ) : ℝ) ^ (3 * h)) := by
              gcongr
          _ ≤ ((h + 1 : ℕ) : ℝ) ^ 3 * (α ^ h * ((h + 1 : ℕ) : ℝ) ^ (3 * h)) :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = α ^ h * (((h + 1 : ℕ) : ℝ) ^ (3 * h) * ((h + 1 : ℕ) : ℝ) ^ 3) := by ring

/-! ### The theorem -/

/-- **Higher-order smoothness of Optimistic Hedge iterates.** There are a real constant $c>0$
and a natural constant $C>0$ with the following property. Let all $m$ players of a finite game
with nonempty action sets and pure-profile losses in $[0,1]$ use `optimisticHedgeRun`.
For a natural horizon $T\ge1$, put $H=\log_2 T$ and take $0<\eta\le c/(m(H+3))$.
Let $\ell_i^t(a)$ be the expected loss of action $a$ for player $i$ in round $t$, and let
$\Delta$ be the unit forward difference in time. For $h,t\in\mathbb N$ with $h\le H$,
$1\le t$, $h\le t$ and $t+h\le T$, every player and action satisfy
$|(\Delta^h\ell_i)^t(a)|\le(Cm\eta)^h(h+1)^{C(h+1)}$.

Source: Daskalakis, Fishelson and Golowich, *Near-Optimal No-Regret Learning in General Games*,
NeurIPS 2021, arXiv:2108.06924v2, Lemma 4.4 and Claim B.9. The range $h\le t$, the form of the
constants and the $h+1$ normalization are specific to the estimate here. -/
theorem abs_fwdDiff_iter_optimisticHedge_loss_le :
    ∃ (c : ℝ) (C : ℕ), 0 < c ∧ 0 < C ∧
      ∀ (m : ℕ) (n : Fin m → ℕ) [∀ i, NeZero (n i)] (u : Fin m → (∀ j, Fin (n j)) → ℝ),
        (∀ i s, 0 ≤ u i s ∧ u i s ≤ 1) → ∀ (T : ℕ) (η : ℝ), 1 ≤ T → 0 < η →
        η ≤ c / (m * (Real.logb 2 T + 3)) →
        ∀ (h t : ℕ), (h : ℝ) ≤ Real.logb 2 T → 1 ≤ t → h ≤ t → t + h ≤ T → ∀ i (a : Fin (n i)),
          |(fwdDiff 1)^[h] (fun τ => (optimisticHedgeRun u η τ).2 i a) t| ≤
            ((C : ℝ) * m * η) ^ h * ((h + 1 : ℕ) : ℝ) ^ (C * (h + 1)) := by
  refine ⟨1 / 400, 1200, by norm_num, by norm_num, ?_⟩
  intro m n _ u hu T η hT hη hηc h t hlog ht1 hht htT i a
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos i
  have hlogT : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) (by exact_mod_cast hT)
  set α : ℝ := 1200 * m * η with hα
  have hα0 : 0 < α := by positivity
  have hηm : η * m * (Real.logb 2 T + 3) ≤ 1 / 400 := by
    rw [le_div_iff₀ (by positivity)] at hηc
    linarith
  -- the bound with exponent `3`, by strong induction on the order
  have key : ∀ h : ℕ, (h : ℝ) ≤ Real.logb 2 T → ∀ t, h ≤ t → t + h ≤ T → ∀ j (b : Fin (n j)),
      |(fwdDiff 1)^[h] (fun τ => (optimisticHedgeRun u η τ).2 j b) t| ≤
        α ^ h * ((h + 1 : ℕ) : ℝ) ^ (3 * (h + 1)) := by
    intro h
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      intro hlog' t ht htT j b
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · subst h0
        have := run_snd_mem (η := η) hu t j b
        simp only [Function.iterate_zero, id_eq, pow_zero, zero_add, Nat.cast_one, one_pow,
          mul_one]
        rw [abs_of_nonneg this.1]
        exact this.2
      · refine step hu hα0 hη ?_ (fun h' hh' => ih h' hh'
          (le_trans (by exact_mod_cast hh'.le) hlog')) h0 ht htT j b
        have h1 : m * (2 * η * ((h : ℝ) + 1)) ≤ 1 / 200 := by nlinarith
        have h2 : m * (6 * η / α) = 1 / 200 := by
          rw [hα]
          field_simp
          ring
        nlinarith
  refine (key h hlog t hht htT i a).trans ?_
  have hb : (1 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 h
  have hp : ((h + 1 : ℕ) : ℝ) ^ (3 * (h + 1)) ≤ ((h + 1 : ℕ) : ℝ) ^ (1200 * (h + 1)) :=
    pow_le_pow_right₀ hb (by omega)
  have hαe : α = ((1200 : ℕ) : ℝ) * m * η := by rw [hα]; norm_num
  rw [← hαe]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

end MathlibExt.GameTheory.OptimisticHedgeSmoothness

namespace MathlibExt.GameTheory.OptimisticHedge

open Finset
open MathlibExt.GameTheory.Regret
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)
open MathlibExt.GameTheory.OptimisticHedgeSmoothness

-- The statement keeps the wanted definition's hypotheses; the run does not use `hη`.
set_option linter.unusedVariables false in
/-- **Optimistic Hedge in a repeated normal-form game.** For finitely many players with
nonempty finite action sets, pure-profile losses in `[0, 1]`, and step size `η > 0`, construct
the mixed-play trajectory and expected-loss feedback. Play starts uniformly, previous losses
start at zero, and every player simultaneously applies normalized exponential reweighting by
`-η * (2 * currentLoss - previousLoss)`. Equivalently, the next play uses cumulative losses
through the current round plus that round's loss as the prediction for the next round.
External regret is the maximum cumulative excess loss over a fixed pure action.

Here `x t` is the page's play in round `t + 1`, whereas `loss (t + 1)` is that round's
expected loss vector against the opponents' independent mixed strategies. Thus `loss 0 = 0`
and the first update uses twice the first loss. `NeZero (n i)` supplies nonempty action sets.
The requested subtype constrains both sequences; it records a construction to be supplied.

Sources: ATLAS, *Optimistic Hedge in a repeated normal-form game*;
A. Rakhlin and K. Sridharan, *Optimization, Learning, and Games with Predictable Sequences*,
NeurIPS 2013, https://arxiv.org/abs/1311.1869;
V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized Learning
in Games*, NeurIPS 2015, https://arxiv.org/abs/1507.00407;
C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General Games*,
NeurIPS 2021, https://arxiv.org/abs/2108.06924. -/
@[nolint unusedArguments]
noncomputable def optimisticHedge (m : ℕ) (n : Fin m → ℕ) [∀ i, NeZero (n i)]
    (cost : Fin m → (∀ i, Fin (n i)) → ℝ)
    (hcost : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1) (η : ℝ) (hη : 0 < η) :
    {run : (ℕ → ∀ i, Fin (n i) → ℝ) × (ℕ → ∀ i, Fin (n i) → ℝ) //
      let x := run.1
      let loss := run.2
      (∀ t i, IsSimplex (x t i)) ∧
      (∀ i a, x 0 i a = 1 / (n i : ℝ)) ∧
      (∀ i, loss 0 i = 0) ∧
      (∀ t i, loss (t + 1) i = pureCost cost (x t) i) ∧
      (∀ t i a, 0 ≤ loss (t + 1) i a ∧ loss (t + 1) i a ≤ 1) ∧
      (∀ t i, 0 < ∑ a, x t i a * Real.exp (-η *
        (2 * loss (t + 1) i a - loss t i a))) ∧
      (∀ t i, x (t + 1) i = expWeight (x t i)
        (fun a => -η * (2 * loss (t + 1) i a - loss t i a))) ∧
      (∀ t i, x (t + 1) i = expWeight (fun _ => 1 / (n i : ℝ))
        (fun a => -η * (cumulativeLoss
          (fun s : Fin (t + 1) => loss (s.val + 1) i) a + loss (t + 1) i a))) ∧
      (∀ T i, externalRegret (fun t : Fin T => x t.val i)
          (fun t : Fin T => loss (t.val + 1) i) =
        Finset.univ.sup' Finset.univ_nonempty (fun a : Fin (n i) =>
          ∑ t : Fin T, ((∑ b, x t.val i b * loss (t.val + 1) i b) -
            loss (t.val + 1) i a)))} :=
  ⟨(fun t => (optimisticHedgeRun cost η t).1, fun t => (optimisticHedgeRun cost η t).2), by
    intro x loss
    have hne (i : Fin m) : (univ : Finset (Fin (n i))).Nonempty := ⟨0, mem_univ _⟩
    refine ⟨fun t i => (isSimplex_iff _).2
        ⟨fun a => (run_fst_pos cost η t i a).le, sum_run_fst cost η t i⟩,
      fun i a => rfl, fun i => rfl, fun t i => rfl,
      fun t i a => run_snd_mem (η := η) hcost (t + 1) i a,
      fun t i => sum_pos (fun a _ => mul_pos (run_fst_pos cost η t i a) (Real.exp_pos _)) (hne i),
      fun t i => rfl, fun t i => ?_, fun T i => ?_⟩
    · -- The cumulative form: restart the run at round `0`.
      have h := run_fst_restart cost η 0 (t + 1) i
      rw [Nat.zero_add] at h
      refine h.trans (congrArg _ (funext fun a => ?_))
      have h0 : (optimisticHedgeRun cost η 0).2 i a = 0 := rfl
      simp only [cumLoss, h0, sub_zero, Nat.zero_add, cumulativeLoss]
      congr 2
      refine (sum_congr rfl fun s _ => ?_).trans
        (Fin.sum_univ_eq_sum_range (fun s => loss (s + 1) i a) (t + 1)).symm
      change (optimisticHedgeRun cost η (1 + s)).2 i a = (optimisticHedgeRun cost η (s + 1)).2 i a
      rw [Nat.add_comm 1 s]
    · -- External regret as the largest cumulative excess loss over a fixed action.
      have key (E : ℝ) (f : Fin (n i) → ℝ) :
          E - univ.inf' (hne i) f = univ.sup' (hne i) fun a => E - f a := by
        refine le_antisymm ?_ (sup'_le _ _ fun a _ => sub_le_sub_left (inf'_le f (mem_univ a)) E)
        obtain ⟨a, -, ha⟩ := exists_mem_eq_inf' (hne i) f
        rw [ha]
        exact le_sup' (fun a => E - f a) (mem_univ a)
      rw [externalRegret, expectedLoss, key]
      refine sup'_congr (hne i) rfl fun a _ => ?_
      simp only [cumulativeLoss, sum_sub_distrib]⟩

end MathlibExt.GameTheory.OptimisticHedge
