/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeGameDynamics
public import MathlibExt.GameTheory.AffineCongestionGame
public import MathlibExt.GameTheory.EmpiricalDeviationsMixed

/-!
# Hedge dynamics in affine congestion games

When every player of an atomic congestion game with nonnegative affine delays runs Hedge, the
expected social cost under the average of the rounds' product distributions is at most `5/2`
times the cost of every profile, up to an error that vanishes as the number of rounds grows
(`expected_socialCost_le_of_affine`).

## Main results

* `expected_socialCost_le_of_affine`: Hedge dynamics in affine congestion games approach the
  `5/2` bound.

## Implementation notes

The proof follows Roughgarden's: the game is `(5/3, 1/3)`-smooth
(`MathlibExt.GameTheory.AffineCongestionGame.isSmooth_of_affine`); each player's regret, the
excess of its expected cost over that of a fixed strategy, is at most `2 M √(T log nᵢ)`, so the
averaged law is a coarse correlated equilibrium up to `2 M √(log nᵢ / T)` for player `i`
(`MathlibExt.GameTheory.EmpiricalDeviations.expectedLoss_sub_cumulativeLoss_mixed`); and the
extension argument, with each player's slack kept separate, gives the bound with
`1 / (1 - 1/3) = 3/2`.

The regret bound comes from the experts form of Hedge: the weights of the game dynamics are the
Hedge weights of the player's expected-cost vectors (`gameDynamics_weights_eq`). Dividing the
losses by `M` and multiplying the rate by `M` leaves the weights unchanged, so the bound
`regret_le_two_sqrt` for losses in `[0, 1]` applies. A player with a single strategy has no
regret.

## References

* T. Roughgarden, *Intrinsic robustness of the price of anarchy*, Journal of the ACM 62(5)
  (2015), Article 32, Example 2.5, Theorem 3.3 with inequality (25), and Remark 3.4.
  <https://theory.stanford.edu/~tim/papers/robust.pdf>
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 17,
  §§2.2–2.3. <https://theory.stanford.edu/~tim/f13/l/l17.pdf>
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Hedge

open Finset Real
open scoped BigOperators
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost productDist othersWeight
  isDistribution_productDist)
open MathlibExt.GameTheory.NoRegretDynamics (socialCost IsSmooth IsDistribution)
open MathlibExt.GameTheory.PotentialGame (CongestionGame)
open MathlibExt.GameTheory.EmpiricalDeviations (mixedLoss expectedLoss_sub_cumulativeLoss_mixed
  isDistribution_expect_productDist sum_productDist_mul_update)
open MathlibExt.GameTheory.Regret (expectedLoss cumulativeLoss)

/-! ### Rescaled losses -/

section Rescale

variable {n : ℕ}

-- Dividing the losses by `M` and multiplying the rate by `M` leaves the Hedge weights unchanged.
private theorem weights_div {η M : ℝ} (hM : M ≠ 0) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ),
      weights η ls w = weights (η * M) (ls.map fun ℓ j => ℓ j / M) w
  | [], _ => rfl
  | ℓ :: ls, w => by
    have hu : update η w ℓ = update (η * M) w fun j => ℓ j / M := by
      funext j
      simp only [update]
      congr 2
      field_simp
    simp only [weights, List.map_cons, hu]
    exact weights_div hM ls _

-- Dividing the losses by `M` and multiplying the rate by `M` divides the algorithm's loss by `M`.
private theorem algLoss_div {η M : ℝ} (hM : M ≠ 0) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ),
      algLoss η ls w = M * algLoss (η * M) (ls.map fun ℓ j => ℓ j / M) w
  | [], _ => by simp [algLoss]
  | ℓ :: ls, w => by
    have hu : update η w ℓ = update (η * M) w fun j => ℓ j / M := by
      funext j
      simp only [update]
      congr 2
      field_simp
    have hr : roundLoss w ℓ = M * roundLoss w fun j => ℓ j / M := by
      simp only [roundLoss, mul_div_assoc', mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      field_simp
    simp only [algLoss, List.map_cons, hu, hr, algLoss_div hM ls, mul_add]

private theorem expertLoss_div {M : ℝ} (i : Fin n) (ls : List (Fin n → ℝ)) :
    expertLoss i (ls.map fun ℓ j => ℓ j / M) = expertLoss i ls / M := by
  simp only [expertLoss, List.map_map]
  induction ls with
  | nil => simp
  | cons ℓ ls ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    rw [ih, add_div]

-- Hedge's regret for losses in `[0, M]` with rate `√(log n / T) / M`.
private theorem regret_le_two_mul_sqrt {M : ℝ} (hM : 0 < M) (ls : List (Fin n → ℝ))
    (hb : ∀ ℓ ∈ ls, ∀ j, 0 ≤ ℓ j ∧ ℓ j ≤ M) (hT : 0 < ls.length) (hn : 1 < n) (i : Fin n) :
    algLoss (√(log n / ls.length) / M) ls (fun _ => 1) - expertLoss i ls ≤
      2 * M * √(ls.length * log n) := by
  have hb' : Bounded (ls.map fun ℓ j => ℓ j / M) := by
    intro ℓ' hℓ' j
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hℓ'
    exact ⟨div_nonneg (hb ℓ hℓ j).1 hM.le, (div_le_one hM).2 (hb ℓ hℓ j).2⟩
  have hlen : (ls.map fun ℓ j => ℓ j / M).length = ls.length := List.length_map _
  have key := regret_le_two_sqrt _ hb' (hlen ▸ hT) hn i
  rw [hlen] at key
  have he : expertLoss i ls = M * expertLoss i (ls.map fun ℓ j => ℓ j / M) := by
    rw [expertLoss_div, mul_div_cancel₀ _ hM.ne']
  rw [algLoss_div hM.ne', div_mul_cancel₀ _ hM.ne', he, ← mul_sub]
  calc M * _ ≤ M * (2 * √(ls.length * log n)) := mul_le_mul_of_nonneg_left key hM.le
    _ = 2 * M * √(ls.length * log n) := by ring

-- With a single expert the algorithm's loss is that expert's loss.
private theorem algLoss_eq_expertLoss_of_unique {η : ℝ} {i : Fin n} (hi : ∀ j, j = i) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ), (∀ j, 0 < w j) →
      algLoss η ls w = expertLoss i ls
  | [], _, _ => by simp [algLoss, expertLoss]
  | ℓ :: ls, w, hw => by
    have hsum : ∀ f : Fin n → ℝ, ∑ j, f j = f i := fun f => by
      rw [Fintype.sum_eq_single i fun j hj => absurd (hi j) hj]
    have hr : roundLoss w ℓ = ℓ i := by
      rw [roundLoss, total, hsum, hsum]
      field_simp [(hw i).ne']
    simp only [algLoss, hr, algLoss_eq_expertLoss_of_unique hi ls _ (update_pos hw ℓ),
      expertLoss, List.map_cons, List.sum_cons]

end Rescale

/-! ### Hedge dynamics as experts Hedge -/

section Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {M : ℝ}
  (hn : ∀ i, 0 < n i) (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M) (η : ι → Set.Ioi (0 : ℝ))

-- The mixed strategies of round `t`.
private noncomputable def mix (t : ℕ) : ∀ i, Fin (n i) → ℝ :=
  fun i => (gameDynamics hn c η t i).2.weights

-- Player `i`'s loss vector in round `t`: the expected costs of its actions against the others.
private noncomputable def lossVec (i : ι) (t : ℕ) : Fin (n i) → ℝ :=
  pureCost (fun j s => (c j s).val) (mix hn c η t) i

-- The loss vectors of the first `T` rounds.
private noncomputable def lossList (i : ι) (T : ℕ) : List (Fin (n i) → ℝ) :=
  List.ofFn fun k : Fin T => lossVec hn c η i k

private theorem lossList_succ (i : ι) (T : ℕ) :
    lossList hn c η i (T + 1) = lossList hn c η i T ++ [lossVec hn c η i T] := by
  simp only [lossList, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

-- The weights of round `t` are the experts Hedge weights after the first `t` loss vectors.
private theorem gameDynamics_weights_eq (i : ι) :
    ∀ t, (gameDynamics hn c η t i).1.val = weights (η i) (lossList hn c η i t) fun _ => 1
  | 0 => by
    funext a
    rw [gameDynamics_weight_zero]
    rfl
  | t + 1 => by
    funext a
    rw [gameDynamics_weight_succ, lossList_succ, weights_append, gameDynamics_weights_eq i t]
    rfl

-- The expected loss of player `i` over `T` rounds is the experts Hedge algorithm's loss.
private theorem sum_mix_mul_lossVec (i : ι) :
    ∀ T, ∑ t : Fin T, ∑ a, mix hn c η t i a * lossVec hn c η i t a =
      algLoss (η i) (lossList hn c η i T) fun _ => 1
  | 0 => by simp [lossList, algLoss]
  | T + 1 => by
    rw [Fin.sum_univ_castSucc, lossList_succ, algLoss_append, ← sum_mix_mul_lossVec i T]
    simp only [Fin.val_castSucc, Fin.val_last, algLoss, add_zero]
    congr 1
    rw [roundLoss, total, ← gameDynamics_weights_eq, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [mix, gameDynamics_probability]
    ring

private theorem sum_lossVec (i : ι) (T : ℕ) (a : Fin (n i)) :
    ∑ t : Fin T, lossVec hn c η i t a = expertLoss a (lossList hn c η i T) := by
  simp only [expertLoss, lossList, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

private theorem mix_nonneg (t : ℕ) (i : ι) (a : Fin (n i)) : 0 ≤ mix hn c η t i a := by
  rw [mix, gameDynamics_probability]
  have hw := (gameDynamics hn c η t i).1.property
  exact div_nonneg (hw a).le (sum_nonneg fun b _ => (hw b).le)

private theorem sum_mix (t : ℕ) (i : ι) : ∑ a, mix hn c η t i a = 1 := by
  simp only [mix, gameDynamics_probability, ← sum_div]
  have hw := (gameDynamics hn c η t i).1.property
  exact div_self (sum_pos (fun b _ => hw b) ⟨⟨0, hn i⟩, mem_univ _⟩).ne'

end Dynamics

/-! ### The regret of each player -/

section Regret

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {M : ℝ}
  (hn : ∀ i, 0 < n i) (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M) (η : ι → Set.Ioi (0 : ℝ))

-- With costs in `[0, M]`, every loss vector lies in `[0, M]`.
private theorem lossVec_mem (hc0 : ∀ j s, 0 ≤ (c j s).val) (i : ι) (t : ℕ) (a : Fin (n i)) :
    0 ≤ lossVec hn c η i t a ∧ lossVec hn c η i t a ≤ M := by
  have hdist := isDistribution_productDist (mix_nonneg hn c η t) (sum_mix hn c η t)
  rw [lossVec, ← sum_productDist_mul_update (fun j s => (c j s).val) (mix hn c η t) i
    (sum_mix hn c η t i) a]
  refine ⟨sum_nonneg fun s _ => mul_nonneg (hdist.1 s) (hc0 i _), ?_⟩
  calc ∑ s, productDist (mix hn c η t) s * (c i (Function.update s i a)).val
      ≤ ∑ s, productDist (mix hn c η t) s * M :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (c i _).property.2 (hdist.1 s)
    _ = M := by rw [← sum_mul, hdist.2, one_mul]

-- Each player's regret against each fixed action is at most `2 M √(T log nᵢ)`.
private theorem gameRegret_le (hc0 : ∀ j s, 0 ≤ (c j s).val) (hM : 0 < M) {T : ℕ} (hT : 0 < T)
    (hη : ∀ i, 2 ≤ n i → (η i : ℝ) = √(log (n i) / T) / M) (i : ι) (a : Fin (n i)) :
    ∑ t : Fin T, ∑ b, mix hn c η t i b * lossVec hn c η i t b -
        ∑ t : Fin T, lossVec hn c η i t a ≤ 2 * M * √(T * log (n i)) := by
  rw [sum_mix_mul_lossVec, sum_lossVec]
  have hlen : (lossList hn c η i T).length = T := List.length_ofFn
  rcases Nat.lt_or_ge 1 (n i) with h2 | h1
  · rw [hη i h2]
    have hb : ∀ ℓ ∈ lossList hn c η i T, ∀ j, 0 ≤ ℓ j ∧ ℓ j ≤ M := by
      intro ℓ hℓ j
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hℓ
      exact lossVec_mem hn c η hc0 i k j
    have hT' : 0 < (lossList hn c η i T).length := by rw [hlen]; exact hT
    have := regret_le_two_mul_sqrt hM (lossList hn c η i T) hb hT' h2 a
    rwa [hlen] at this
  · have hone : ∀ j : Fin (n i), j = a := fun j => Fin.ext (by omega)
    rw [algLoss_eq_expertLoss_of_unique hone _ _ fun _ => one_pos, sub_self]
    positivity

end Regret

/-! ### The extension theorem with a slack for each player -/

-- Roughgarden's extension argument, with player `i`'s deviation gain bounded by `ε i`.
private theorem expected_socialCost_le_of_gaps {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [DecidableEq ι] {cost : ι → (∀ i, S i) → ℝ} {lam mu : ℝ}
    {σ : (∀ i, S i) → ℝ} (hsm : IsSmooth cost lam mu) (hσ : IsDistribution σ) (ε : ι → ℝ)
    (hgap : ∀ i a, ∑ s, σ s * cost i s ≤ ∑ s, σ s * cost i (Function.update s i a) + ε i)
    (t : ∀ i, S i) :
    (1 - mu) * ∑ s, σ s * socialCost cost s ≤ lam * socialCost cost t + ∑ i, ε i := by
  have hexp : ∑ s, σ s * socialCost cost s = ∑ i, ∑ s, σ s * cost i s := by
    simp only [socialCost, mul_sum]
    exact sum_comm
  have hdev : ∑ i, ∑ s, σ s * cost i s ≤
      ∑ s, σ s * ∑ i, cost i (Function.update s i (t i)) + ∑ i, ε i := by
    calc ∑ i, ∑ s, σ s * cost i s
        ≤ ∑ i, (∑ s, σ s * cost i (Function.update s i (t i)) + ε i) :=
          sum_le_sum fun i _ => hgap i (t i)
      _ = _ := by
          rw [sum_add_distrib, sum_comm]
          simp only [mul_sum]
  have hsmooth : ∑ s, σ s * ∑ i, cost i (Function.update s i (t i)) ≤
      lam * socialCost cost t + mu * ∑ s, σ s * socialCost cost s := by
    calc ∑ s, σ s * ∑ i, cost i (Function.update s i (t i))
        ≤ ∑ s, σ s * (lam * socialCost cost t + mu * socialCost cost s) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsm s t) (hσ.1 s)
      _ = _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hσ.2, mul_sum]
          congr 1
          · ring
          · exact sum_congr rfl fun s _ => by ring
  rw [← hexp] at hdev
  linarith

/-! ### Hedge dynamics in affine congestion games -/

-- `√(T x) / T = √(x / T)` for `T > 0` and `x ≥ 0`.
private theorem sqrt_mul_div_self {T x : ℝ} (hT : 0 < T) (hx : 0 ≤ x) :
    √(T * x) / T = √(x / T) := by
  rw [show T * x = x / T * T ^ 2 by field_simp, sqrt_mul (div_nonneg hx hT.le), sqrt_sq hT.le,
    mul_div_assoc, div_self hT.ne', mul_one]

/-- **Hedge dynamics in affine congestion games approach the 5/2 bound.** In an atomic
congestion game with nonnegative affine latencies, $d_e(k) = a_e k + b_e$ with
$a_e, b_e \ge 0$, whose player costs are bounded by $M > 0$, if every player $i$ runs Hedge for
$T \ge 1$ rounds with learning rate $\eta_i = \sqrt{\ln |S_i| / T}/M$, then the expected social
cost under the time-averaged outcome distribution is at most

$$\tfrac52\, C(s^*) + 3 M \sum_i \sqrt{\ln |S_i| / T}$$

for every profile $s^*$.

Here the strategies of player $i$ are indexed by `Fin (n i)`, with $n_i = |S_i| \ge 1$, and Hedge
is run on the costs $c_i(s) \in [-M, M]$, which equal the game's costs. The time-averaged outcome
distribution is the average, over the rounds $t = 0, \dots, T - 1$, of the product of the players'
mixed strategies in round $t$. A player with a single strategy, for whom the rate
$\sqrt{\ln 1 / T}/M$ is $0$, may use any positive rate: its play is the same for every rate.

Source's version: Roughgarden's Theorem 3.3 bounds the time-averaged cost of sequences of pure
outcomes in which every player has vanishing regret, through inequality (25), and his Remark 3.4
extends it to sequences of distributions on outcomes. Lecture 17 states the regret bound
$2\sqrt{\ln n / T}$ for the multiplicative weights algorithm with the update
$w(a)(1 - \varepsilon)^{c(a)}$ and $\varepsilon = \sqrt{\ln n / T} \le 1/2$, for costs in
$[0, 1]$; the Hedge dynamics here use the update $w(a) e^{-\eta c(a)}$.

Source: T. Roughgarden, *Intrinsic robustness of the price of anarchy*, Journal of the ACM 62(5)
(2015), Article 32, Example 2.5 (p. 6), Theorem 3.3 with inequality (25) (p. 14) and Remark 3.4
(p. 15), with the page numbers of the author's version of 14 July 2015 (the version read),
<https://theory.stanford.edu/~tim/papers/robust.pdf>; T. Roughgarden, *CS364A: Algorithmic Game
Theory*, Stanford University, Fall 2013, Lecture 17, §2.2 and the proof of Theorem 2.1 in §2.3
(pp. 4–7), <https://theory.stanford.edu/~tim/f13/l/l17.pdf>. -/
theorem expected_socialCost_le_of_affine {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R]
    [DecidableEq R] {n : ι → ℕ} (hn : ∀ i, 0 < n i) (G : CongestionGame ι R fun i => Fin (n i))
    {a b : R → ℝ} (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hdelay : ∀ e k, G.delay e k = a e * k + b e) {M : ℝ} (hM : 0 < M)
    (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M) (hc : ∀ i s, (c i s).val = G.cost i s)
    {T : ℕ} (hT : 0 < T) (η : ι → Set.Ioi (0 : ℝ))
    (hη : ∀ i, 2 ≤ n i → (η i : ℝ) = √(log (n i) / T) / M) (sStar : ∀ i, Fin (n i)) :
    ∑ s, (𝔼 t : Fin T, productDist fun i => (gameDynamics hn c η t i).2.weights) s *
        socialCost G.cost s ≤
      5 / 2 * socialCost G.cost sStar + 3 * M * ∑ i, √(log (n i) / T) := by
  have : NeZero T := ⟨hT.ne'⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  -- The costs are nonnegative.
  have hcost0 : ∀ i s, 0 ≤ G.cost i s := fun i s => by
    simp only [CongestionGame.cost, hdelay]
    exact sum_nonneg fun e _ => add_nonneg (mul_nonneg (ha e) (Nat.cast_nonneg _)) (hb e)
  have hc0 : ∀ j s, 0 ≤ (c j s).val := fun j s => (hc j s).symm ▸ hcost0 j s
  have hcost : (fun j s => (c j s).val) = G.cost := funext fun j => funext fun s => hc j s
  set σ : Fin T → ∀ i, Fin (n i) → ℝ := fun t => mix hn c η t with hσ
  -- Each player's deviation gain under the averaged law is at most `2 M √(log nᵢ / T)`.
  have hgap : ∀ i k, ∑ s, (𝔼 t, productDist (σ t)) s * G.cost i s ≤
      ∑ s, (𝔼 t, productDist (σ t)) s * G.cost i (Function.update s i k) +
        2 * M * √(log (n i) / T) := by
    intro i k
    have hid := expectedLoss_sub_cumulativeLoss_mixed (fun j s => (c j s).val) (σ := σ) i
      (fun t => sum_mix hn c η t i) k
    have hreg := gameRegret_le hn c η hc0 hM hT hη i k
    have hlhs : expectedLoss (fun t => σ t i) (mixedLoss (fun j s => (c j s).val) σ i) -
        cumulativeLoss (mixedLoss (fun j s => (c j s).val) σ i) k =
          ∑ t : Fin T, ∑ b, mix hn c η t i b * lossVec hn c η i t b -
            ∑ t : Fin T, lossVec hn c η i t k := rfl
    rw [← hlhs, hid] at hreg
    simp only [hc] at hreg
    have hlog : 0 ≤ log (n i : ℝ) := log_nonneg (by exact_mod_cast hn i)
    have key : ∑ s, (𝔼 t, productDist (σ t)) s * G.cost i s -
        ∑ s, (𝔼 t, productDist (σ t)) s * G.cost i (Function.update s i k) ≤
          2 * M * √(log (n i) / T) := by
      rw [← sqrt_mul_div_self hTr hlog, mul_div_assoc', le_div_iff₀ hTr, mul_comm]
      exact hreg
    linarith
  have hdist : IsDistribution (𝔼 t, productDist (σ t)) :=
    isDistribution_expect_productDist (fun t => mix_nonneg hn c η t) fun t => sum_mix hn c η t
  have hsm := MathlibExt.GameTheory.AffineCongestionGame.isSmooth_of_affine G ha hb hdelay
  have := expected_socialCost_le_of_gaps hsm hdist (fun i => 2 * M * √(log (n i) / T)) hgap sStar
  rw [← mul_sum] at this
  change ∑ s, (𝔼 t, productDist (σ t)) s * socialCost G.cost s ≤ _
  linarith

end Cslib.MachineLearning.Hedge
