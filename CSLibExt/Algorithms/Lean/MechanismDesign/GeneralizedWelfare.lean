/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Single-agent mechanism design with a generalized social welfare objective

Conitzer and Sandholm (2003, §6, Theorem 3) consider one type-reporting agent with a finite
type set `Θ`, a finite nonempty outcome set `O`, a utility table `u : Θ → O → α`, a prior `γ`
on `Θ` and an objective `g`. The objective is a *generalized social welfare function*
(Definition 2) when `g θ o = u θ o + v o` for a table `v : O → α`, the interests of silent
agents that do not report. A deterministic mechanism with payments (Definition 3) is an outcome
rule `o : Θ → O` and a payment rule `π : Θ → α`, where `π θ` is paid *to* the agent. With
quasilinear utility it is nonmanipulable (Definition 4) when no type gains by misreporting.

Theorem 3: choose, for each type, an outcome maximizing `g θ ·`, and pay the agent the silent
component `v` of the chosen outcome. The resulting mechanism is nonmanipulable, maximizes `g`
at every type and hence maximizes its weighted sum over all outcome rules for nonnegative weights.
For a probability distribution this sum is expected welfare. The threshold problem (Definition 5)
then takes `O(|Θ| |O|)` arithmetic operations, including the final comparison.

This file formalizes the theorem for explicit tables indexed by `Fin n` (types) and
`Fin (m + 1)` (outcomes, nonempty by construction), with values in any linearly ordered
commutative ring `α` (for example `ℚ` or `ℝ`).

* `firstArgmax` is the rowwise scan. It keeps the earliest maximizer, so ties are broken toward
  the smallest outcome index (`lt_firstArgmax_of_lt`), and it is a maximizer (`le_firstArgmax`).
  `isNonmanipulable_of_maximizes` shows that *any* maximizing tie choice works, with payments
  `v (sel θ) + c` for any constant `c` (so the Clarke-style shift `c = -max v` is covered).
* `mechanism` is the constructed mechanism; `mechanism_isNonmanipulable`,
  `objective_le_chosen` and `expectedValue_le_chosen` are the three claims of the theorem, and
  `samdDecide_eq_true_iff` is the decision equivalence. The signed transfer is the payment
  `v (chosen θ)` to the agent, equivalently the charge `-v (chosen θ)` (`mechanism_charge`).
* When the objective is supplied as a table `g` instead of `v`, `recoverV` reconstructs `v`
  from a reference type and `checkGeneralizedWelfare` decides the promise
  `IsGeneralizedWelfare` exactly. For nonnegative weights, `samdDecideG_eq_true_iff` says the
  answer is true exactly when the promise holds and a truthful mechanism reaches the threshold.
* Costs are counted in Cslib's `TimeM` monad with cost `ℕ × ℕ`: the first coordinate counts
  comparisons of two values of `α`, the second counts ring operations (additions,
  subtractions, multiplications) on values of `α`. Table lookups, index manipulation and
  constructing results are free. `samdDecideT_time` is the exact count
  `(n * m + 1, n * (m + 1) + 2 * n)`.

The counts treat each arithmetic operation as one step. Comparing binary rationals can require
reading many digits, and the numerators and denominators of partial sums may grow with `n`.
The count also treats looking up an entry as free: it does not charge for reading a serial
encoding of the input tables or for writing the result.
No bit-complexity bound is proved here.

Outside the theorem: when the objective is given succinctly (for example as a program rather
than as a table), evaluating `g` may itself be expensive, and nothing here bounds that cost.

## References

- V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from
  the single-agent setting*, Proceedings of the 5th International Conference on Electronic
  Commerce (ICEC), 2003, §§2–3 (Definitions 1–5) and §6 (Theorem 3).
-/

namespace CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

open Cslib.Algorithms.Lean
open Finset

/-- Operation counts: `(comparisons, ring operations)`. -/
abbrev Cost := ℕ × ℕ

/-! ### Counted tabulation of a finite family -/

section Tabulate

variable {T : Type} [AddCommMonoid T] {δ : Type*}

/-- Evaluate a counted computation at every index of `Fin k`, in increasing order, and collect
the results as a table. The cost is the sum of the costs of the entries. -/
def tabulateT : {k : ℕ} → (Fin k → TimeM T δ) → TimeM T (Fin k → δ)
  | 0, _ => pure Fin.elim0
  | k + 1, f => do
    let x ← f 0
    let r ← tabulateT (fun i => f i.succ)
    pure (Fin.cons x r : Fin (k + 1) → δ)

@[simp]
theorem tabulateT_ret : ∀ {k : ℕ} (f : Fin k → TimeM T δ),
    (tabulateT f).ret = fun i => (f i).ret
  | 0, _ => funext fun i => i.elim0
  | k + 1, f => by
    funext i
    simp only [tabulateT, TimeM.ret_bind, TimeM.ret_pure, tabulateT_ret]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp]
theorem tabulateT_time : ∀ {k : ℕ} (f : Fin k → TimeM T δ),
    (tabulateT f).time = ∑ i, (f i).time
  | 0, _ => by simp [tabulateT]
  | k + 1, f => by
    simp [tabulateT, tabulateT_time, Fin.sum_univ_succ]

end Tabulate

/-! ### The rowwise scan and its tie rule -/

section Argmax

variable {β : Type*} [LinearOrder β]

/-- Scan the outcomes `0, 1, …, m` and keep the earliest maximizer of `f`: a later outcome
replaces the current one only when it is strictly better. -/
def firstArgmax : {m : ℕ} → (Fin (m + 1) → β) → Fin (m + 1)
  | 0, _ => 0
  | m + 1, f =>
    if f (firstArgmax fun j : Fin (m + 1) => f j.castSucc).castSucc < f (Fin.last (m + 1)) then
      Fin.last (m + 1)
    else (firstArgmax fun j : Fin (m + 1) => f j.castSucc).castSucc

/-- The scan returns a maximizer. -/
theorem le_firstArgmax : ∀ {m : ℕ} (f : Fin (m + 1) → β) (j : Fin (m + 1)),
    f j ≤ f (firstArgmax f)
  | 0, f, j => by rw [Fin.fin_one_eq_zero j]; exact le_rfl
  | m + 1, f, j => by
    have ih := le_firstArgmax (fun j : Fin (m + 1) => f j.castSucc)
    simp only [firstArgmax]
    split_ifs with h
    · induction j using Fin.lastCases with
      | last => exact le_rfl
      | cast i => exact (ih i).trans h.le
    · induction j using Fin.lastCases with
      | last => exact not_lt.mp h
      | cast i => exact ih i

/-- Tie rule: every outcome before the returned one is strictly worse, so the scan returns the
least-indexed maximizer. -/
theorem lt_firstArgmax_of_lt : ∀ {m : ℕ} (f : Fin (m + 1) → β) (j : Fin (m + 1)),
    j < firstArgmax f → f j < f (firstArgmax f)
  | 0, f, j, hj => by
    rw [Fin.fin_one_eq_zero j] at hj
    exact absurd hj (lt_irrefl _)
  | m + 1, f, j, hj => by
    have ih := lt_firstArgmax_of_lt (fun j : Fin (m + 1) => f j.castSucc)
    have hle := le_firstArgmax (fun j : Fin (m + 1) => f j.castSucc)
    simp only [firstArgmax] at hj ⊢
    split_ifs at hj ⊢ with h
    · induction j using Fin.lastCases with
      | last => exact absurd hj (lt_irrefl _)
      | cast i => exact (hle i).trans_lt h
    · induction j using Fin.lastCases with
      | last => exact absurd hj (not_lt.mpr (Fin.le_last _))
      | cast i => exact ih i (Fin.castSucc_lt_castSucc_iff.mp hj)

/-- The returned outcome is the least maximizer: it precedes every outcome of equal value. -/
theorem firstArgmax_le_of_eq {m : ℕ} (f : Fin (m + 1) → β) (j : Fin (m + 1))
    (hj : f j = f (firstArgmax f)) : firstArgmax f ≤ j :=
  not_lt.mp fun h => (lt_firstArgmax_of_lt f j h).ne hj

/-- The scan with one comparison counted for each of the `m` comparisons it performs. -/
def firstArgmaxT : {m : ℕ} → (Fin (m + 1) → β) → TimeM Cost (Fin (m + 1))
  | 0, _ => pure 0
  | m + 1, f => do
    let r ← firstArgmaxT fun j : Fin (m + 1) => f j.castSucc
    TimeM.tick (1, 0)
    pure (if f r.castSucc < f (Fin.last (m + 1)) then Fin.last (m + 1) else r.castSucc)

@[simp]
theorem firstArgmaxT_ret : ∀ {m : ℕ} (f : Fin (m + 1) → β),
    (firstArgmaxT f).ret = firstArgmax f
  | 0, _ => rfl
  | m + 1, f => by simp [firstArgmaxT, firstArgmax, firstArgmaxT_ret]

@[simp]
theorem firstArgmaxT_time : ∀ {m : ℕ} (f : Fin (m + 1) → β),
    (firstArgmaxT f).time = (m, 0)
  | 0, _ => rfl
  | m + 1, f => by simp [firstArgmaxT, firstArgmaxT_time]

end Argmax

/-! ### Instances, mechanisms and nonmanipulability -/

variable {α : Type} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {n m : ℕ}

/-- An explicit single-agent instance with a generalized social welfare objective
(Conitzer–Sandholm Definitions 1, 2 and 5): utility table `u`, silent-agent table `v`, type
weights and threshold. Weighted optimality requires nonnegative weights; their weighted sum is
an expected objective when they also sum to one. -/
structure Instance (α : Type*) (n m : ℕ) where
  /-- Agent utility `u θ o` for type `θ` and outcome `o`. -/
  u : Fin n → Fin (m + 1) → α
  /-- Value `v o` of outcome `o` to the silent agents. -/
  v : Fin (m + 1) → α
  /-- Weight of each type; a prior distribution when nonnegative with sum one. -/
  prior : Fin n → α
  /-- Threshold `G` of the decision problem. -/
  threshold : α

/-- The generalized social welfare objective `g θ o = u θ o + v o`. -/
def objective (I : Instance α n m) (θ : Fin n) (o : Fin (m + 1)) : α :=
  I.u θ o + I.v o

/-- A deterministic single-agent mechanism with payments: an outcome rule and the payment made
*to* the agent at each report (Conitzer–Sandholm Definition 3). Payments are signed. -/
structure DetMech (α : Type*) (n m : ℕ) where
  /-- Outcome selected at each report. -/
  outcome : Fin n → Fin (m + 1)
  /-- Payment to the agent at each report; negative values are charges. -/
  pay : Fin n → α

/-- The charge to the agent, the negative of the payment. -/
def DetMech.charge (M : DetMech α n m) (θ : Fin n) : α :=
  -M.pay θ

/-- Quasilinear utility of an agent of type `θ` that reports `θ'`. -/
def agentUtility (u : Fin n → Fin (m + 1) → α) (M : DetMech α n m) (θ θ' : Fin n) : α :=
  u θ (M.outcome θ') + M.pay θ'

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem agentUtility_eq_sub_charge (u : Fin n → Fin (m + 1) → α) (M : DetMech α n m)
    (θ θ' : Fin n) : agentUtility u M θ θ' = u θ (M.outcome θ') - M.charge θ' := by
  simp [agentUtility, DetMech.charge, sub_eq_add_neg]

/-- Nonmanipulability (Conitzer–Sandholm Definition 4, deterministic with payments): no type
gains by reporting another type. -/
def IsNonmanipulable (u : Fin n → Fin (m + 1) → α) (M : DetMech α n m) : Prop :=
  ∀ θ θ' : Fin n, agentUtility u M θ θ' ≤ agentUtility u M θ θ

/-- Weighted sum of outcome scores; an expectation for nonnegative weights summing to one. -/
def expectedValue (prior : Fin n → α) (g : Fin n → Fin (m + 1) → α)
    (o : Fin n → Fin (m + 1)) : α :=
  ∑ θ, prior θ * g θ (o θ)

/-- Any outcome rule that maximizes `u θ · + v ·` at every type, with payment `v (sel θ) + c`
to the agent for a constant `c`, is nonmanipulable. -/
theorem isNonmanipulable_of_maximizes (u : Fin n → Fin (m + 1) → α) (v : Fin (m + 1) → α)
    (sel : Fin n → Fin (m + 1)) (c : α)
    (hsel : ∀ θ o, u θ o + v o ≤ u θ (sel θ) + v (sel θ)) :
    IsNonmanipulable u ⟨sel, fun θ => v (sel θ) + c⟩ := by
  intro θ θ'
  have := hsel θ (sel θ')
  simp only [agentUtility]
  linarith

/-- Without the silent-agent transfer the payment rule is identically zero; this is the
mechanism whose failure the exercise in the test file exhibits. -/
def withoutTransfer (sel : Fin n → Fin (m + 1)) : DetMech α n m :=
  ⟨sel, fun _ => 0⟩

/-! ### The Conitzer–Sandholm mechanism -/

/-- The outcome chosen at type `θ`: the least-indexed maximizer of `g θ ·`. -/
def chosen (I : Instance α n m) (θ : Fin n) : Fin (m + 1) :=
  firstArgmax (objective I θ)

/-- The constructed mechanism: rowwise maximizer, payment `v (chosen θ)` to the agent. -/
def mechanism (I : Instance α n m) : DetMech α n m :=
  ⟨chosen I, fun θ => I.v (chosen I θ)⟩

omit [IsStrictOrderedRing α] in
/-- Pointwise optimality: at every type the chosen outcome maximizes the objective. -/
theorem objective_le_chosen (I : Instance α n m) (θ : Fin n) (o : Fin (m + 1)) :
    objective I θ o ≤ objective I θ (chosen I θ) :=
  le_firstArgmax _ o

omit [IsStrictOrderedRing α] in
/-- Tie handling: an outcome with a smaller index than the chosen one is strictly worse. -/
theorem objective_lt_chosen_of_lt (I : Instance α n m) (θ : Fin n) (o : Fin (m + 1))
    (h : o < chosen I θ) : objective I θ o < objective I θ (chosen I θ) :=
  lt_firstArgmax_of_lt _ o h

omit [IsStrictOrderedRing α] in
/-- The signed transfer: the agent is charged `-v (chosen θ)`. -/
theorem mechanism_charge (I : Instance α n m) (θ : Fin n) :
    (mechanism I).charge θ = -I.v (chosen I θ) :=
  rfl

/-- **Conitzer–Sandholm Theorem 3, incentives.** The constructed mechanism is nonmanipulable. -/
theorem mechanism_isNonmanipulable (I : Instance α n m) :
    IsNonmanipulable I.u (mechanism I) := by
  have h := isNonmanipulable_of_maximizes I.u I.v (chosen I) 0
    (fun θ o => objective_le_chosen I θ o)
  simpa [mechanism] using h

/-- With nonnegative weights, no outcome rule has a larger weighted objective than the rowwise
maximizer. This bounds expected welfare when those weights sum to one (Conitzer–Sandholm, Thm 3). -/
theorem expectedValue_le_chosen (I : Instance α n m) (hp : ∀ θ, 0 ≤ I.prior θ)
    (o : Fin n → Fin (m + 1)) :
    expectedValue I.prior (objective I) o ≤ expectedValue I.prior (objective I) (chosen I) :=
  sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (objective_le_chosen I θ (o θ)) (hp θ)

/-- Some truthful deterministic mechanism reaches the threshold in weighted objective. For a
probability distribution this is the expected-objective threshold of Conitzer–Sandholm Def. 5. -/
def SAMDYes (I : Instance α n m) : Prop :=
  ∃ M : DetMech α n m, IsNonmanipulable I.u M ∧
    I.threshold ≤ expectedValue I.prior (objective I) M.outcome

/-- The decision procedure: compare the threshold with the constructed mechanism's value. -/
def samdDecide (I : Instance α n m) : Bool :=
  decide (I.threshold ≤ expectedValue I.prior (objective I) (chosen I))

/-- **Conitzer–Sandholm Theorem 3, decision.** With nonnegative prior weights, the procedure
answers `true` exactly on yes-instances. -/
theorem samdDecide_eq_true_iff (I : Instance α n m) (hp : ∀ θ, 0 ≤ I.prior θ) :
    samdDecide I = true ↔ SAMDYes I := by
  simp only [samdDecide, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨mechanism I, mechanism_isNonmanipulable I, h⟩
  · rintro ⟨M, -, hM⟩
    exact hM.trans (expectedValue_le_chosen I hp M.outcome)

/-! ### Objective supplied as a table: recovering `v` -/

/-- Reconstruct the silent component from a reference type: `v o = g θ₀ o - u θ₀ o`. -/
def recoverV (u g : Fin n → Fin (m + 1) → α) (θ₀ : Fin n) (o : Fin (m + 1)) : α :=
  g θ₀ o - u θ₀ o

/-- The promise of Conitzer–Sandholm Definition 2: `g` decomposes as `u` plus a function of
the outcome alone. -/
def IsGeneralizedWelfare (u g : Fin n → Fin (m + 1) → α) : Prop :=
  ∃ v : Fin (m + 1) → α, ∀ θ o, g θ o = u θ o + v o

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- Under the promise, the recovered table is a valid decomposition. -/
theorem eq_add_recoverV (u g : Fin n → Fin (m + 1) → α) (θ₀ : Fin n)
    (h : IsGeneralizedWelfare u g) (θ : Fin n) (o : Fin (m + 1)) :
    g θ o = u θ o + recoverV u g θ₀ o := by
  obtain ⟨v, hv⟩ := h
  simp only [recoverV, hv]
  ring

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- The decomposition is unique: every valid `v` equals the recovered one. -/
theorem recoverV_eq (u g : Fin n → Fin (m + 1) → α) (θ₀ : Fin n) (v : Fin (m + 1) → α)
    (hv : ∀ θ o, g θ o = u θ o + v o) : recoverV u g θ₀ = v := by
  funext o
  simp [recoverV, hv]

/-- Checker for the promise: every entry agrees with the decomposition recovered from `θ₀`. -/
def checkGeneralizedWelfare (u g : Fin n → Fin (m + 1) → α) (θ₀ : Fin n) : Bool :=
  decide (∀ θ o, g θ o = u θ o + recoverV u g θ₀ o)

omit [IsStrictOrderedRing α] in
/-- The checker decides the promise exactly. -/
theorem checkGeneralizedWelfare_iff (u g : Fin n → Fin (m + 1) → α) (θ₀ : Fin n) :
    checkGeneralizedWelfare u g θ₀ = true ↔ IsGeneralizedWelfare u g := by
  simp only [checkGeneralizedWelfare, decide_eq_true_eq]
  exact ⟨fun h => ⟨_, h⟩, fun h => eq_add_recoverV u g θ₀ h⟩

/-- A single-agent instance whose objective is given as a table `g`. -/
structure GInstance (α : Type*) (n m : ℕ) where
  /-- Agent utility table. -/
  u : Fin n → Fin (m + 1) → α
  /-- Objective table. -/
  g : Fin n → Fin (m + 1) → α
  /-- Weight of each type; a prior distribution when nonnegative with sum one. -/
  prior : Fin n → α
  /-- Threshold of the decision problem. -/
  threshold : α

/-- The instance with the silent component recovered from the reference type `θ₀`. -/
def GInstance.toInstance (J : GInstance α n m) (θ₀ : Fin n) : Instance α n m :=
  ⟨J.u, recoverV J.u J.g θ₀, J.prior, J.threshold⟩

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- Under the promise, the recovered instance has the supplied objective. -/
theorem GInstance.objective_toInstance (J : GInstance α n m) (θ₀ : Fin n)
    (h : IsGeneralizedWelfare J.u J.g) : objective (J.toInstance θ₀) = J.g := by
  funext θ o
  exact (eq_add_recoverV J.u J.g θ₀ h θ o).symm

/-- Some truthful deterministic rule has `∑ θ, p θ * g θ (o θ) ≥ G`, with no promise on `g`. -/
def GInstance.SAMDYes (J : GInstance α n m) : Prop :=
  ∃ M : DetMech α n m, IsNonmanipulable J.u M ∧
    J.threshold ≤ expectedValue J.prior J.g M.outcome

/-- Check the promise, then decide on the recovered instance. -/
def samdDecideG (J : GInstance α n m) (θ₀ : Fin n) : Bool :=
  checkGeneralizedWelfare J.u J.g θ₀ && samdDecide (J.toInstance θ₀)

/-- For a reference type and nonnegative type weights, the checker returns `true` exactly when
`g` has a welfare decomposition and some truthful mechanism reaches the weighted threshold. -/
theorem samdDecideG_eq_true_iff (J : GInstance α n m) (θ₀ : Fin n) (hp : ∀ θ, 0 ≤ J.prior θ) :
    samdDecideG J θ₀ = true ↔ IsGeneralizedWelfare J.u J.g ∧ J.SAMDYes := by
  simp only [samdDecideG, Bool.and_eq_true, checkGeneralizedWelfare_iff]
  refine and_congr_right fun h => ?_
  rw [samdDecide_eq_true_iff _ hp, SAMDYes, GInstance.SAMDYes,
    GInstance.objective_toInstance J θ₀ h]
  rfl

/-- The mechanism built from the recovered table is nonmanipulable for `u` whatever `g` is:
incentives never depend on the promise, only optimality for `g` does. -/
theorem mechanism_toInstance_isNonmanipulable (J : GInstance α n m) (θ₀ : Fin n) :
    IsNonmanipulable J.u (mechanism (J.toInstance θ₀)) :=
  mechanism_isNonmanipulable (J.toInstance θ₀)

/-! ### Bridge to dominant-strategy incentive compatibility -/

/-- For real values, nonmanipulability is the one-agent case of
`IsDominantStrategyIncentiveCompatible`, with the payment absorbed into the outcome and
quasilinear utility `u θ o + p`. -/
theorem isNonmanipulable_iff_isDominantStrategyIncentiveCompatible
    (u : Fin n → Fin (m + 1) → ℝ) (M : DetMech ℝ n m) :
    IsNonmanipulable u M ↔
      MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible
        (ι := Unit) (Θ := fun _ => Fin n) (O := Fin (m + 1) × ℝ)
        (fun _ θ x => u θ x.1 + x.2) (fun θ => (M.outcome (θ ()), M.pay (θ ()))) := by
  constructor
  · intro h i θ θi'
    cases i
    simpa [agentUtility, Function.update_self] using h (θ ()) θi'
  · intro h θ θ'
    simpa [agentUtility, Function.update_self] using h () (fun _ => θ) θ'

/-! ### Counted construction and decision -/

/-- Form the row `g θ ·`, one addition per outcome. -/
def objectiveRowT (I : Instance α n m) (θ : Fin n) : TimeM Cost (Fin (m + 1) → α) :=
  tabulateT fun o => do
    TimeM.tick (0, 1)
    pure (I.u θ o + I.v o)

/-- Process one type: form its row, scan it, and record the chosen outcome, the payment and
the chosen objective value. -/
def rowT (I : Instance α n m) (θ : Fin n) : TimeM Cost (Fin (m + 1) × α × α) := do
  let g ← objectiveRowT I θ
  let o ← firstArgmaxT g
  pure (o, I.v o, g o)

/-- At each type return the first maximizing outcome, payment to the agent, and score, in order. -/
def rowsT (I : Instance α n m) : TimeM Cost (Fin n → Fin (m + 1) × α × α) :=
  tabulateT (rowT I)

/-- The counted construction of the mechanism. -/
def mechanismT (I : Instance α n m) : TimeM Cost (DetMech α n m) := do
  let r ← rowsT I
  pure ⟨fun θ => (r θ).1, fun θ => (r θ).2.1⟩

/-- Counted weighted sum `∑ i, p i * w i`: one multiplication and one addition per term. -/
def weightedSumT : {k : ℕ} → (Fin k → α) → (Fin k → α) → TimeM Cost α
  | 0, _, _ => pure 0
  | _ + 1, p, w => do
    let s ← weightedSumT (fun i => p i.succ) (fun i => w i.succ)
    TimeM.tick (0, 2)
    pure (p 0 * w 0 + s)

/-- Compare the weighted score to the threshold; it is an expectation for probability weights. -/
def samdDecideT (I : Instance α n m) : TimeM Cost Bool := do
  let r ← rowsT I
  let e ← weightedSumT I.prior (fun θ => (r θ).2.2)
  TimeM.tick (1, 0)
  pure (decide (I.threshold ≤ e))

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem objectiveRowT_ret (I : Instance α n m) (θ : Fin n) :
    (objectiveRowT I θ).ret = objective I θ := by
  funext o
  simp [objectiveRowT, objective]

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem objectiveRowT_time (I : Instance α n m) (θ : Fin n) :
    (objectiveRowT I θ).time = (0, m + 1) := by
  simp [objectiveRowT, sum_const, Prod.smul_mk]

omit [IsStrictOrderedRing α] in
theorem rowsT_ret (I : Instance α n m) :
    (rowsT I).ret = fun θ => (chosen I θ, I.v (chosen I θ), objective I θ (chosen I θ)) := by
  funext θ
  simp [rowsT, rowT, objectiveRowT_ret, chosen]

omit [IsStrictOrderedRing α] in
theorem rowsT_time (I : Instance α n m) : (rowsT I).time = (n * m, n * (m + 1)) := by
  simp [rowsT, rowT, objectiveRowT_time, sum_const, Prod.smul_mk]

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem weightedSumT_ret : ∀ {k : ℕ} (p w : Fin k → α),
    (weightedSumT p w).ret = ∑ i, p i * w i
  | 0, _, _ => by simp [weightedSumT]
  | k + 1, p, w => by simp [weightedSumT, weightedSumT_ret, Fin.sum_univ_succ]

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem weightedSumT_time : ∀ {k : ℕ} (p w : Fin k → α),
    (weightedSumT p w).time = (0, 2 * k)
  | 0, _, _ => rfl
  | k + 1, p, w => by
    simp only [weightedSumT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      weightedSumT_time, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
    ring

omit [IsStrictOrderedRing α] in
/-- The counted construction returns the constructed mechanism. -/
theorem mechanismT_ret (I : Instance α n m) : (mechanismT I).ret = mechanism I := by
  simp [mechanismT, rowsT_ret, mechanism]

omit [IsStrictOrderedRing α] in
/-- The construction makes `n * m` comparisons and `n * (m + 1)` additions. -/
theorem mechanismT_time (I : Instance α n m) : (mechanismT I).time = (n * m, n * (m + 1)) := by
  simp [mechanismT, rowsT_time]

omit [IsStrictOrderedRing α] in
/-- The counted decision procedure returns the decision. -/
theorem samdDecideT_ret (I : Instance α n m) : (samdDecideT I).ret = samdDecide I := by
  simp only [samdDecideT, TimeM.ret_bind, TimeM.ret_pure, rowsT_ret, weightedSumT_ret, samdDecide,
    expectedValue]
  exact decide_eq_decide.mpr Iff.rfl

omit [IsStrictOrderedRing α] in
/-- Exact operation count of the decision procedure: `n * m + 1` comparisons and
`n * (m + 1) + 2 * n` ring operations. -/
theorem samdDecideT_time (I : Instance α n m) :
    (samdDecideT I).time = (n * m + 1, n * (m + 1) + 2 * n) := by
  simp [samdDecideT, rowsT_time, weightedSumT_time]

omit [IsStrictOrderedRing α] in
/-- The operation count is linear in the table size `|Θ| * |O| = n * (m + 1)`. -/
theorem samdDecideT_ops_le (I : Instance α n m) :
    (samdDecideT I).time.1 + (samdDecideT I).time.2 ≤ 3 * (n * (m + 1)) + 1 := by
  rw [samdDecideT_time]
  dsimp only
  nlinarith [Nat.zero_le n, Nat.zero_le m]

end CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
