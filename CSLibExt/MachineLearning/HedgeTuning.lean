/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeHoeffding

/-!
# Hedge: the sharp tuned bound, rescaled costs and gains, and two worked rounds

`algLoss_le_hoeffding` gives, for losses in `[0, 1]`, unit initial weights and `η > 0`, the
Hoeffding bound `L ≤ L_i + log n / η + η T / 8` (Cesa-Bianchi and Lugosi, *Prediction, Learning,
and Games*, 2006, §2.2, Theorem 2.2). This file derives the consequences used in the course.

## Main results

* `regret_le_hoeffding`: the regret form `L - L_i ≤ log n / η + η T / 8`.
* `sqrt_le_hoeffdingBound`: `√(T log n / 2) ≤ log n / η + η T / 8` for every `η > 0`, and
  `hoeffdingBound_tuned`: for `log n > 0` and `T > 0` equality holds at `η = √(8 log n / T)`, so the
  tuned rate is the best this bound can give.
* `regret_le_sqrt_half`: with `η = √(8 log n / T)`, `n ≥ 2` and `T ≥ 1`, the regret is at most
  `√(T log n / 2)`.
* `normalizeLoss`, `algCost`, `costRegret_le`, `costRegret_le_sqrt_half`: costs in `[a, b]` with
  `a < b`, run on the normalized losses `(c - a) / (b - a)`, have regret at most `(b - a)` times
  the bound.
* `algCost_eq_expertLoss_of_forall_eq`: the degenerate interval `a = b`, where the regret is `0`.
* `algGain`, `gainRegret_le`, `gainRegret_le_sqrt_half`: gains in `[a, b]`, through the losses
  `(b - g) / (b - a)`.
* `algLoss_eq_expertLoss_of_const`: when every round gives all experts the same loss, Hedge's
  loss equals every expert's loss.
* `drawProb`, `drawLoss`: the probability and the realized loss of a sequence of draws of one
  expert per round from Hedge's normalized weights; `drawProb_nonneg`, `sum_drawProb`: for a fixed
  loss sequence and positive weights on `n > 0` experts, the draw probabilities are a probability
  distribution on the draw sequences of length `T`.
* `TwoRounds.regret_eq`: two rounds of losses `(0, 1)`: the regret against the perfect expert is
  `1 / 2 + 1 / (1 + e^η)`; `TwoRounds.realized_gt`: following the bad expert twice has positive
  probability and realized regret above the tuned bound.

## Loss model

`algLoss` is the mixture loss: each round the weighted average of the experts' losses, which is
the expected loss of following one expert drawn from the normalized weights (that identity is the
definition of expectation and is not restated in Lean). Cesa-Bianchi and
Lugosi state Theorem 2.2 for the loss of the averaged prediction under a convex loss; by
convexity that loss is at most the mixture loss, so the bound here is the one their proof
establishes before that step.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Hedge

open Finset Real

variable {n : ℕ}

/-! ### The tuned Hoeffding bound -/

/-- **The Hoeffding regret bound** (Cesa-Bianchi and Lugosi 2006, Theorem 2.2): for losses in
`[0, 1]`, unit initial weights and `η > 0`, the regret against every expert is at most
`log n / η + η T / 8`. -/
theorem regret_le_hoeffding {η : ℝ} (hη : 0 < η) (ls : List (Fin n → ℝ)) (hb : Bounded ls)
    (i : Fin n) :
    algLoss η ls (fun _ => 1) - expertLoss i ls ≤ log n / η + η * ls.length / 8 := by
  have := algLoss_le_hoeffding hη ls hb i
  linarith

/-- The right-hand side `L / η + η T / 8` of the Hoeffding regret bound, with `L = log n`. -/
noncomputable def hoeffdingBound (L η T : ℝ) : ℝ := L / η + η * T / 8

/-- **A lower bound for the Hoeffding bound.** For `T > 0`, `L ≥ 0` and every `η > 0`,
`√(T L / 2) ≤ L / η + η T / 8`. For `L > 0` equality holds at `η = √(8 L / T)`
(`hoeffdingBound_tuned`); for `L = 0` the infimum `0` is not attained by any `η > 0`. -/
theorem sqrt_le_hoeffdingBound {η T L : ℝ} (hη : 0 < η) (hT : 0 < T) (hL : 0 ≤ L) :
    √(T * L / 2) ≤ hoeffdingBound L η T := by
  unfold hoeffdingBound
  set s := √(T * L / 2) with hs
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hss : s ^ 2 = T * L / 2 := sq_sqrt (by positivity)
  rw [div_add_div _ _ hη.ne' (by norm_num : (8 : ℝ) ≠ 0), le_div_iff₀ (by positivity)]
  have key : 0 ≤ (η * T - 4 * s) ^ 2 := sq_nonneg _
  have : s * (η * 8) * T ≤ (L * 8 + η * (η * T)) * T := by nlinarith
  exact le_of_mul_le_mul_right this hT

/-- **The tuned rate attains the lower bound**: for `T > 0` and `L > 0`, at `η = √(8 L / T)`,
`L / η + η T / 8 = √(T L / 2)`. -/
theorem hoeffdingBound_tuned {T L : ℝ} (hT : 0 < T) (hL : 0 < L) :
    hoeffdingBound L (√(8 * L / T)) T = √(T * L / 2) := by
  unfold hoeffdingBound
  set s := √(T * L / 2) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = T * L / 2 := sq_sqrt (by positivity)
  have hη : √(8 * L / T) = 4 * s / T := by
    have : 8 * L / T = (4 * s / T) ^ 2 := by
      rw [div_pow, mul_pow, hss]; field_simp; ring
    rw [this, sqrt_sq (by positivity)]
  rw [hη]
  field_simp
  nlinarith [hss]

/-- **The sharp tuned bound for Hedge** (Cesa-Bianchi and Lugosi 2006, §2.2): for losses in
`[0, 1]` over `T ≥ 1` rounds and `n ≥ 2` experts, Hedge from unit weights with
`η = √(8 log n / T)` has regret at most `√(T log n / 2)` against every expert. -/
theorem regret_le_sqrt_half (ls : List (Fin n → ℝ)) (hb : Bounded ls) (hT : 0 < ls.length)
    (hn : 1 < n) (i : Fin n) :
    algLoss (√(8 * log n / ls.length)) ls (fun _ => 1) - expertLoss i ls ≤
      √(ls.length * log n / 2) := by
  have hTpos : (0 : ℝ) < ls.length := by exact_mod_cast hT
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  have hηpos : 0 < √(8 * log n / ls.length) := sqrt_pos.2 (by positivity)
  have h := regret_le_hoeffding hηpos ls hb i
  rwa [← hoeffdingBound, hoeffdingBound_tuned hTpos hlog] at h

/-! ### Costs in an interval `[a, b]` -/

/-- The normalized loss vector `(c - a) / (b - a)` of a cost vector `c`. -/
noncomputable def normalizeLoss (a b : ℝ) (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (c i - a) / (b - a)

/-- **Hedge run on normalized costs, paid in the original costs.** The weights evolve by the
Hedge update on the normalized losses `(c - a) / (b - a)`; each round the algorithm pays the
weighted average of the round's original costs `c`. -/
noncomputable def algCost (η a b : ℝ) : List (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | [], _ => 0
  | c :: cs, w => roundLoss w c + algCost η a b cs (update η w (normalizeLoss a b c))

/-- An affine change of the losses moves the round loss affinely, for weights of nonzero total. -/
theorem roundLoss_affine {w ℓ : Fin n → ℝ} (hW : total w ≠ 0) (a s : ℝ) :
    roundLoss w (fun i => a + s * ℓ i) = a + s * roundLoss w ℓ := by
  have h : ∑ i, w i * (a + s * ℓ i) = a * total w + s * ∑ i, w i * ℓ i := by
    simp only [total, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  unfold roundLoss
  rw [h]
  field_simp

/-- Positive weights on at least one expert have positive total. -/
theorem total_pos {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hn : 0 < n) : 0 < total w :=
  sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, mem_univ _⟩

/-- **Rescaling identity for the algorithm.** Let `n > 0`, `a < b`, `η` any real, and `w` positive
initial weights on the `n` experts. For every list of `T` cost vectors, the cost paid by Hedge run
on the normalized losses (`algCost`) equals `T a + (b - a) L`, where `L` is the Hedge loss on the
normalized losses `(c - a) / (b - a)`. (With `n = 0` the left side is `0`, so the identity can
fail when `T a ≠ 0`.) -/
theorem algCost_eq_algLoss_normalize {η a b : ℝ} (hab : a < b) (hn : 0 < n) :
    ∀ (cs : List (Fin n → ℝ)) (w : Fin n → ℝ), (∀ i, 0 < w i) →
      algCost η a b cs w = cs.length * a + (b - a) * algLoss η (cs.map (normalizeLoss a b)) w
  | [], _, _ => by simp [algCost, algLoss]
  | c :: cs, w, hw => by
      have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
      have hc : c = fun i => a + (b - a) * normalizeLoss a b c i := by
        funext i; simp only [normalizeLoss]; field_simp; ring
      have ih := algCost_eq_algLoss_normalize (η := η) hab hn cs
        (update η w (normalizeLoss a b c)) (update_pos hw _)
      have hr : roundLoss w c = a + (b - a) * roundLoss w (normalizeLoss a b c) := by
        conv_lhs => rw [hc]
        exact roundLoss_affine (total_pos hw hn).ne' a (b - a)
      simp only [algCost, algLoss, List.map_cons, List.length_cons, ih, hr]
      push_cast
      ring

/-- **Rescaling identity for an expert.** For `a < b`, every expert `i` and every list of `T`
cost vectors, expert `i`'s total cost equals `T a + (b - a) L_i`, where
`L_i = ∑_t (c_t(i) - a) / (b - a)` is its total normalized loss. -/
theorem expertLoss_eq_expertLoss_normalize {a b : ℝ} (hab : a < b) (i : Fin n) :
    ∀ cs : List (Fin n → ℝ),
      expertLoss i cs = cs.length * a + (b - a) * expertLoss i (cs.map (normalizeLoss a b))
  | [] => by simp [expertLoss]
  | c :: cs => by
      have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
      have ih := expertLoss_eq_expertLoss_normalize hab i cs
      simp only [expertLoss, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [ih]
      simp only [normalizeLoss]
      push_cast
      field_simp
      ring

/-- Costs in `[a, b]` with `a < b` normalize to losses in `[0, 1]`. -/
theorem bounded_map_normalizeLoss {a b : ℝ} (hab : a < b) (cs : List (Fin n → ℝ))
    (hcs : ∀ c ∈ cs, ∀ i, a ≤ c i ∧ c i ≤ b) : Bounded (cs.map (normalizeLoss a b)) := by
  intro ℓ hℓ i
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hℓ
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨div_nonneg (by linarith [(hcs c hc i).1]) hba.le, (div_le_one hba).2 ?_⟩
  linarith [(hcs c hc i).2]

/-- **Regret for costs in `[a, b]`**: let `a < b`, `η > 0`, and let every cost of the `T` rounds
lie in `[a, b]`. Hedge run on the normalized losses from unit initial weights, with learning rate
`η`, pays at most `(b - a) (log n / η + η T / 8)` more than every expert `i`. -/
theorem costRegret_le {η a b : ℝ} (hη : 0 < η) (hab : a < b) (cs : List (Fin n → ℝ))
    (hcs : ∀ c ∈ cs, ∀ i, a ≤ c i ∧ c i ≤ b) (i : Fin n) :
    algCost η a b cs (fun _ => 1) - expertLoss i cs ≤
      (b - a) * (log n / η + η * cs.length / 8) := by
  have hn : 0 < n := Fin.pos i
  have h := regret_le_hoeffding hη _ (bounded_map_normalizeLoss hab cs hcs) i
  rw [List.length_map] at h
  rw [algCost_eq_algLoss_normalize hab hn cs _ (fun _ => one_pos),
    expertLoss_eq_expertLoss_normalize hab i cs]
  have hba : 0 ≤ b - a := (sub_pos.2 hab).le
  nlinarith

/-- **The tuned bound for costs in `[a, b]`**: let `a < b`, `n ≥ 2` experts and `T ≥ 1` rounds whose
costs all lie in `[a, b]`. Hedge run on the normalized losses from unit initial weights, with the
tuned rate `η = √(8 log n / T)`, pays at most `(b - a) √(T log n / 2)` more than every expert
`i`. -/
theorem costRegret_le_sqrt_half {a b : ℝ} (hab : a < b) (cs : List (Fin n → ℝ))
    (hcs : ∀ c ∈ cs, ∀ i, a ≤ c i ∧ c i ≤ b) (hT : 0 < cs.length) (hn : 1 < n) (i : Fin n) :
    algCost (√(8 * log n / cs.length)) a b cs (fun _ => 1) - expertLoss i cs ≤
      (b - a) * √(cs.length * log n / 2) := by
  have h := regret_le_sqrt_half _ (bounded_map_normalizeLoss hab cs hcs)
    (by rwa [List.length_map]) hn i
  rw [List.length_map] at h
  rw [algCost_eq_algLoss_normalize hab (by omega) cs _ (fun _ => one_pos),
    expertLoss_eq_expertLoss_normalize hab i cs]
  have hba : 0 ≤ b - a := (sub_pos.2 hab).le
  nlinarith

/-- A round in which every expert has the same loss `κ` costs exactly `κ` under any weights of
nonzero total. -/
theorem roundLoss_const {w ℓ : Fin n → ℝ} (hW : total w ≠ 0) {κ : ℝ} (hℓ : ∀ i, ℓ i = κ) :
    roundLoss w ℓ = κ := by
  have h : ℓ = fun i => κ + 0 * ℓ i := by funext i; rw [hℓ i]; ring
  rw [h, roundLoss_affine hW]
  ring

/-- **The degenerate interval `a = b`**: when every cost equals `a`, the algorithm pays exactly
what every expert pays, for every learning rate and all positive initial weights, because each
round's weighted average of a constant vector is that constant. -/
theorem algCost_eq_expertLoss_of_forall_eq {η a : ℝ} :
    ∀ (cs : List (Fin n → ℝ)) (w : Fin n → ℝ), (∀ i, 0 < w i) →
      (∀ c ∈ cs, ∀ i, c i = a) → ∀ i, algCost η a a cs w = expertLoss i cs
  | [], _, _, _, _ => by simp [algCost, expertLoss]
  | c :: cs, w, hw, hcs, i => by
      have hn : 0 < n := Fin.pos i
      have hc : ∀ j, c j = a := hcs c List.mem_cons_self
      have ih := algCost_eq_expertLoss_of_forall_eq (η := η) cs
        (update η w (normalizeLoss a a c)) (update_pos hw _)
        (fun c' h => hcs c' (List.mem_cons_of_mem _ h)) i
      simp only [algCost, expertLoss, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, roundLoss_const (total_pos hw hn).ne' hc, hc i]

/-- **Constant losses give zero regret exactly**: if in every round all experts suffer the same
loss, Hedge (from any positive weights, with any learning rate) suffers exactly the loss of every
expert. -/
theorem algLoss_eq_expertLoss_of_const {η : ℝ} :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ), (∀ i, 0 < w i) →
      (∀ ℓ ∈ ls, ∀ i j, ℓ i = ℓ j) → ∀ i, algLoss η ls w = expertLoss i ls
  | [], _, _, _, _ => by simp [algLoss, expertLoss]
  | ℓ :: ls, w, hw, hc, i => by
      have hn : 0 < n := Fin.pos i
      have ih := algLoss_eq_expertLoss_of_const (η := η) ls (update η w ℓ) (update_pos hw _)
        (fun ℓ' h => hc ℓ' (List.mem_cons_of_mem _ h)) i
      simp only [algLoss, expertLoss, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, roundLoss_const (total_pos hw hn).ne' (fun j => hc ℓ List.mem_cons_self j i)]

/-! ### Gains in an interval `[a, b]` -/

/-- **Hedge run on gains in `[a, b]`, measured as gain**: the gains `g` are run as the costs
`-g ∈ [-b, -a]` (normalized losses `(b - g) / (b - a)`), and the collected gain is minus the cost
paid. -/
noncomputable def algGain (η a b : ℝ) (gs : List (Fin n → ℝ)) (w : Fin n → ℝ) : ℝ :=
  -algCost η (-b) (-a) (gs.map fun g j => -g j) w

/-- Negating every gain negates each expert's total. -/
theorem expertLoss_map_neg (i : Fin n) :
    ∀ gs : List (Fin n → ℝ), expertLoss i (gs.map fun g j => -g j) = -expertLoss i gs
  | [] => by simp [expertLoss]
  | g :: gs => by
      have ih := expertLoss_map_neg i gs
      simp only [expertLoss, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- **Regret for gains in `[a, b]`**: let `a < b`, `η > 0`, and let every gain of the `T` rounds
lie in `[a, b]`. The gains `g` are run as the costs `-g ∈ [-b, -a]`, that is as the normalized
losses `(b - g) / (b - a)`, by Hedge from unit initial weights with learning rate `η`. Against
every expert `i`, expert `i`'s total gain minus the gain collected by the algorithm
(`algGain`) is at most `(b - a) (log n / η + η T / 8)`; the bound against the best expert
follows by taking `i` to be that expert. -/
theorem gainRegret_le {η a b : ℝ} (hη : 0 < η) (hab : a < b) (gs : List (Fin n → ℝ))
    (hgs : ∀ g ∈ gs, ∀ i, a ≤ g i ∧ g i ≤ b) (i : Fin n) :
    expertLoss i gs - algGain η a b gs (fun _ => 1) ≤
      (b - a) * (log n / η + η * gs.length / 8) := by
  unfold algGain
  have hneg := expertLoss_map_neg i gs
  have h := costRegret_le hη (neg_lt_neg hab) (gs.map fun g j => -g j)
    (fun c hc j => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
      exact ⟨neg_le_neg (hgs g hg j).2, neg_le_neg (hgs g hg j).1⟩) i
  rw [hneg, List.length_map] at h
  linarith

/-- **The tuned bound for gains in `[a, b]`**: let `a < b`, `n ≥ 2` experts and `T ≥ 1` rounds whose
gains all lie in `[a, b]`. Run as in `gainRegret_le` from unit initial weights with the tuned rate
`η = √(8 log n / T)`, the algorithm's gain falls short of every expert `i`'s total gain by at most
`(b - a) √(T log n / 2)`. -/
theorem gainRegret_le_sqrt_half {a b : ℝ} (hab : a < b) (gs : List (Fin n → ℝ))
    (hgs : ∀ g ∈ gs, ∀ i, a ≤ g i ∧ g i ≤ b) (hT : 0 < gs.length) (hn : 1 < n) (i : Fin n) :
    expertLoss i gs - algGain (√(8 * log n / gs.length)) a b gs (fun _ => 1) ≤
      (b - a) * √(gs.length * log n / 2) := by
  unfold algGain
  have hneg := expertLoss_map_neg i gs
  have h := costRegret_le_sqrt_half (neg_lt_neg hab) (gs.map fun g j => -g j)
    (fun c hc j => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
      exact ⟨neg_le_neg (hgs g hg j).2, neg_le_neg (hgs g hg j).1⟩)
    (by rwa [List.length_map]) hn i
  rw [hneg, List.length_map] at h
  linarith

/-! ### Drawing one expert per round -/

/-- **The probability of a sequence of draws.** Fix the loss vectors in advance (an oblivious
adversary) and positive initial weights. A learner that follows one expert per round, drawn from
Hedge's normalized weights, draws the experts `i₁, …, i_T` with probability
`∏_t (w_t(i_t) / ∑_j w_t(j))`: with the losses fixed, the weights do not depend on the draws, so
the draws are independent across rounds. A single fixed loss list does not in general describe an
adaptive adversary, whose later losses may depend on earlier draws. A list of draws of the wrong
length gets `0`. -/
noncomputable def drawProb (η : ℝ) : List (Fin n → ℝ) → (Fin n → ℝ) → List (Fin n) → ℝ
  | [], _, [] => 1
  | ℓ :: ls, w, i :: is => w i / total w * drawProb η ls (update η w ℓ) is
  | _, _, _ => 0

/-- The raw path weights `drawProb` are nonnegative for nonnegative initial weights. (If all
initial weights are `0`, a nonempty horizon has total mass `0`; `sum_drawProb` assumes positive
weights.) -/
theorem drawProb_nonneg {η : ℝ} :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∀ is, 0 ≤ drawProb η ls w is
  | [], _, _, [] => by simp [drawProb]
  | [], _, _, _ :: _ => by simp [drawProb]
  | _ :: _, _, _, [] => by simp [drawProb]
  | ℓ :: ls, w, hw, i :: is => by
      have hW : 0 ≤ total w := sum_nonneg fun j _ => hw j
      exact mul_nonneg (div_nonneg (hw i) hW)
        (drawProb_nonneg ls (update η w ℓ) (fun j => mul_nonneg (hw j) (exp_pos _).le) is)

/-- **Draw probabilities form a probability distribution**: for a fixed list of `T` loss vectors
and positive initial weights on `n > 0` experts, the probabilities of the `n ^ T` draw sequences of
length `T` (written as `List.ofFn d` for `d : Fin T → Fin n`) add up to `1`. -/
theorem sum_drawProb {η : ℝ} (hn : 0 < n) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ), (∀ i, 0 < w i) →
      ∑ d : Fin ls.length → Fin n, drawProb η ls w (List.ofFn d) = 1
  | [], _, _ => by simp [drawProb]
  | ℓ :: ls, w, hw => by
      have ih := sum_drawProb (η := η) hn ls (update η w ℓ) (update_pos hw ℓ)
      have hW : total w ≠ 0 := (total_pos hw hn).ne'
      simp only [List.length_cons]
      rw [← (Fin.consEquiv fun _ : Fin (ls.length + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, drawProb,
        ← mul_sum, ih, mul_one]
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hW

/-- **The realized loss of a sequence of draws**: `∑_t ℓ_t(i_t)`. Lists of different lengths are
truncated to their common length. -/
def drawLoss : List (Fin n → ℝ) → List (Fin n) → ℝ
  | ℓ :: ls, i :: is => ℓ i + drawLoss ls is
  | _, _ => 0

/-! ### Worked example: two rounds against a perfect expert -/

namespace TwoRounds

/-- The loss vector `(0, 1)`: expert `0` is perfect, expert `1` always errs. -/
def loss : Fin 2 → ℝ := ![0, 1]

/-- **Two rounds with a perfect expert.** On the rounds `(0, 1), (0, 1)` Hedge from unit weights
pays `1 / 2` in the first round and `e^{-η} / (1 + e^{-η}) = 1 / (1 + e^η)` in the second,
so its regret against the perfect expert is `1 / 2 + 1 / (1 + e^η)`. -/
theorem regret_eq (η : ℝ) :
    algLoss η [loss, loss] (fun _ => 1) - expertLoss 0 [loss, loss]
      = 1 / 2 + 1 / (1 + exp η) := by
  have he : exp (-η) = (exp η)⁻¹ := exp_neg η
  have hpos : 0 < exp η := exp_pos η
  simp only [algLoss, roundLoss, update, total, expertLoss, loss, Fin.sum_univ_two,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, mul_one, exp_zero, he]
  field_simp
  ring

/-- For `η > 0`, the regret `1 / 2 + 1 / (1 + e^η)` obeys the Hoeffding bound
`log 2 / η + η / 4`. -/
theorem regret_le {η : ℝ} (hη : 0 < η) :
    1 / 2 + 1 / (1 + exp η) ≤ log 2 / η + η * 2 / 8 := by
  have hb : Bounded [loss, loss] := by
    intro ℓ hℓ i
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hℓ
    subst hℓ
    fin_cases i <;> simp [loss]
  have h := regret_le_hoeffding hη _ hb 0
  rw [regret_eq] at h
  simpa using h

/-- **No pathwise guarantee for one random draw.** Following expert `1` in both rounds has
positive probability under Hedge's draws (`drawProb`), for every learning rate, and its realized
regret against the perfect expert is `2`, which exceeds the tuned bound `√(T log n / 2) = √(log 2)`
for `T = n = 2`. The bound controls the mixture (expected) loss, not every realization. -/
theorem realized_gt (η : ℝ) :
    0 < drawProb η [loss, loss] (fun _ => 1) [1, 1] ∧
      √((2 : ℕ) * log (2 : ℕ) / 2) < drawLoss [loss, loss] [1, 1] - expertLoss 0 [loss, loss] := by
  have hpos : ∀ i, 0 < update η (fun _ : Fin 2 => (1 : ℝ)) loss i :=
    update_pos (fun _ => one_pos) _
  have htot : 0 < total (update η (fun _ : Fin 2 => (1 : ℝ)) loss) := total_pos hpos (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [drawProb, mul_one]
    exact mul_pos (by simp [total]) (div_pos (hpos 1) htot)
  have hl : log 2 < 1 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have := add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hl0 : 0 < log 2 := log_pos (by norm_num)
  have hs : √((2 : ℕ) * log (2 : ℕ) / 2) < 1 := by
    rw [sqrt_lt' one_pos]; push_cast; nlinarith
  simp only [drawLoss, expertLoss, loss, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

end TwoRounds

end Cslib.MachineLearning.Hedge
