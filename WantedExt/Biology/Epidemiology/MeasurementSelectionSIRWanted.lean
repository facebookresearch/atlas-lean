/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! # NP-hardness of measurement selection for network SIR rate identification

Ye, Paré and Sundaram (2022) study a discrete-time networked SIR model on a weighted directed
graph. Each node `i` carries susceptible, infected and recovered fractions that evolve by

`x i (k+1) = (1 - h δ) * x i k + h β * s i k * ∑ j, a i j * x j k`,
`r i (k+1) = r i k + h δ * x i k`,  with `s i k = 1 - x i k - r i k`,

with the infection rate `β` and the recovery rate `δ` unknown and everything else known. A
measurement selection strategy is a set of individual readings `x i k` or `r i k` over a time
window, each with its own cost, and the Parameter Identification Measurement Selection (PIMS)
problem of their Problem 4.3 asks for a cheapest selection from which `β` and `δ` can be
identified. Their Theorem 4.4 is that PIMS is NP-hard.

Identification is expressed here as it is meant: a selection identifies the rates when no two
admissible rate pairs produce the same readings everywhere on the selection. The source instead
characterises identifiability by a rank condition, `r_max(I) = 2`, on a matrix of coefficient
rows assembled from the selection, where a row counts only when the measurements determine its
entries; that characterisation is a result of the source's §4, not its definition of the
problem, and it is the characterisation rather than the problem that the rank condition states.
Stating identifiability directly therefore keeps the problem the source's own without
formalising its notion of a coefficient being "determined".

Source: Lintao Ye, Philip E. Paré and Shreyas Sundaram, *Parameter Estimation in Epidemic Spread
Networks Using Limited Measurements*, SIAM Journal on Control and Optimization 60 (2022) 2015–
2042, [arXiv:2105.04750](https://arxiv.org/abs/2105.04750): §3 for the model and its standing
assumptions, Definition 4.1 and Problem 4.3 for the problem, and Theorem 4.4 for its hardness.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace WantedExt.Biology.Epidemiology.MeasurementSelectionSIRWanted

/-- An instance stores `(n - 1, t₁, t₂, A, x₀, c, b, budget)`: the node count less one, the
window, the `n²` edge weights row by row, the `n` initial infected fractions, the costs of the
`n * (t₂ - t₁ + 1)` infected readings and of the recovered ones, and the cost budget, every
rational given as a pair `(numerator, denominator)`. Naturals use the repository's binary
encoding, and products and lists its canonical self-delimiting encoding. -/
abbrev Instance :=
  ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ)

namespace Instance

variable (i : Instance)

/-- The number of nodes, `n = (i.1) + 1`, so an instance has at least one node. -/
def size : ℕ := i.1 + 1

/-- The first time step of the measurement window. -/
def tStart : ℕ := i.2.1

/-- The last time step of the measurement window. -/
def tEnd : ℕ := i.2.2.1

/-- The rational at position `p` of a list of numerator–denominator pairs, `0` out of range. -/
def entry (l : List (ℕ × ℕ)) (p : ℕ) : ℚ :=
  let q := l.getD p (0, 1)
  (q.1 : ℚ) / q.2

/-- The edge weight `a u v`, stored row by row. -/
def weight (u v : ℕ) : ℚ := entry i.2.2.2.1 (u * i.size + v)

/-- The initial infected fraction of node `u`. -/
def initInfected (u : ℕ) : ℚ := entry i.2.2.2.2.1 u

/-- The cost of reading the infected fraction of node `u` at step `k`. -/
def costInfected (k u : ℕ) : ℚ := entry i.2.2.2.2.2.1 ((k - i.tStart) * i.size + u)

/-- The cost of reading the recovered fraction of node `u` at step `k`. -/
def costRecovered (k u : ℕ) : ℚ := entry i.2.2.2.2.2.2.1 ((k - i.tStart) * i.size + u)

/-- The cost budget of the decision problem. -/
def budget : ℚ := entry [i.2.2.2.2.2.2.2] 0

/-- The sampling parameter, fixed to one: the source's `h` scales `β` and `δ` and plays no part
in the hardness, and an instance carries the weights and rates that matter. -/
def step (_i : Instance) : ℚ := 1

end Instance

open Instance

/-- **The trajectory of the networked SIR model.** `traj i β δ k u` is the pair of the infected
and recovered fractions of node `u` at step `k`, from the instance's initial infected fractions
and no initial recovered ones, by the source's (1). -/
def traj (i : Instance) (β δ : ℚ) : ℕ → ℕ → ℚ × ℚ
  | 0, u => (i.initInfected u, 0)
  | k + 1, u =>
    let x := fun v => (traj i β δ k v).1
    let r := (traj i β δ k u).2
    ((1 - i.step * δ) * x u
        + i.step * β * (1 - x u - r) * ((List.range i.size).map (fun v => i.weight u v * x v)).sum,
      r + i.step * δ * x u)

/-- The infected fraction of node `u` at step `k`. -/
def infected (i : Instance) (β δ : ℚ) (k u : ℕ) : ℚ := (traj i β δ k u).1

/-- The recovered fraction of node `u` at step `k`. -/
def recovered (i : Instance) (β δ : ℚ) (k u : ℕ) : ℚ := (traj i β δ k u).2

/-- **Admissible rates.** The source's Assumptions 3.1 and 3.2: both rates are positive, the
recovery rate is small enough that the infected fraction cannot go negative, and the infection
rate is small enough that the weighted exposure of each node is below one. -/
def Admissible (i : Instance) (β δ : ℚ) : Prop :=
  0 < β ∧ 0 < δ ∧ i.step * δ < 1 ∧
    ∀ u < i.size, i.step * β * ((List.range i.size).map (fun v => i.weight u v)).sum < 1

/-- **A measurement.** A step, a node, and whether the reading is of the infected fraction
(`true`) or of the recovered fraction (`false`). -/
abbrev Measurement := ℕ × ℕ × Bool

/-- The value a measurement reads off the trajectory. -/
def reading (i : Instance) (β δ : ℚ) (m : Measurement) : ℚ :=
  if m.2.2 then infected i β δ m.1 m.2.1 else recovered i β δ m.1 m.2.1

/-- **The available measurements.** Every node at every step of the window, in either
compartment: the source's `I_{t₁:t₂}`. -/
def available (i : Instance) : Finset Measurement :=
  (Finset.Icc i.tStart i.tEnd) ×ˢ (Finset.range i.size) ×ˢ (Finset.univ : Finset Bool)

/-- **The cost of a selection**, the source's (11). -/
def cost (i : Instance) (I : Finset Measurement) : ℚ :=
  ∑ m ∈ I, if m.2.2 then i.costInfected m.1 m.2.1 else i.costRecovered m.1 m.2.1

/-- **A selection identifies the rates** when no two admissible rate pairs agree on every
measurement of the selection: from noiseless readings of exactly these quantities, `β` and `δ`
are determined. The source shows this holds exactly when its coefficient matrix has rank two. -/
def Identifies (i : Instance) (I : Finset Measurement) : Prop :=
  ∀ β δ β' δ' : ℚ, Admissible i β δ → Admissible i β' δ' →
    (∀ m ∈ I, reading i β δ m = reading i β' δ' m) → β = β' ∧ δ = δ'

/-- **A well-formed instance.** The window is nonempty, every stored rational has a positive
denominator, and the initial infected fractions and weights are the ones the model needs:
fractions in `[0, 1)`, at least one node initially infected, and nonnegative weights. -/
def WellFormed (i : Instance) : Prop :=
  i.tStart < i.tEnd ∧
    (∀ p ∈ i.2.2.2.1, 0 < p.2) ∧ (∀ p ∈ i.2.2.2.2.1, 0 < p.2) ∧
    (∀ p ∈ i.2.2.2.2.2.1, 0 < p.2) ∧ (∀ p ∈ i.2.2.2.2.2.2.1, 0 < p.2) ∧
    0 < i.2.2.2.2.2.2.2.2 ∧
    (∀ u < i.size, 0 ≤ i.initInfected u ∧ i.initInfected u < 1) ∧
    (∃ u < i.size, 0 < i.initInfected u) ∧
    ∀ u < i.size, ∀ v < i.size, 0 ≤ i.weight u v

open Classical in
/-- **The PIMS decision problem.** Accepts exactly the bitstrings that decode to a well-formed
instance admitting a selection within the budget that identifies the rates. Undecodable and
malformed instances are rejected. -/
noncomputable def pimsDec : Cslib.Complexity.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (WellFormed i ∧
      ∃ I ⊆ available i, cost i I ≤ i.budget ∧ Identifies i I)
  | none => false

/-- **An exact optimizer** returns, on every well-formed instance, the least cost of an
identifying selection, and attains it. -/
def IsExactOptimizer (optimum : Instance → ℚ) : Prop :=
  ∀ i, WellFormed i → (∃ I ⊆ available i, Identifies i I) →
    (∃ I ⊆ available i, Identifies i I ∧ cost i I = optimum i) ∧
      ∀ I ⊆ available i, Identifies i I → optimum i ≤ cost i I

open Classical in
/-- A single exact optimization query compared with the instance's budget, rejecting
undecodable and malformed instances and those admitting no identifying selection. -/
noncomputable def exactOptimizerDec (optimum : Instance → ℚ) :
    Cslib.Complexity.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (WellFormed i ∧ (∃ I ⊆ available i, Identifies i I) ∧
      optimum i ≤ i.budget)
  | none => false

/-- **Theorem 4.4 of Ye, Paré and Sundaram (2022): the PIMS problem is NP-hard.** Deciding
whether a networked SIR instance admits a measurement selection within its budget from which the
infection and recovery rates can be identified is NP-hard, and consequently so is exact
optimization: comparing any correct exact optimizer with the budget gives an NP-hard language.

The source proves the hardness by a reduction from the minimum-cost set cover problem, given in
its appendix; neither that reduction nor the theorem is proved here.

Source: Lintao Ye, Philip E. Paré and Shreyas Sundaram, *Parameter Estimation in Epidemic Spread
Networks Using Limited Measurements*, SIAM Journal on Control and Optimization 60 (2022)
2015–2042, [arXiv:2105.04750](https://arxiv.org/abs/2105.04750), Problem 4.3 and Theorem 4.4. -/
public theorem_wanted pimsDec_npHard :
    Cslib.Complexity.NPHard pimsDec ∧
      ∀ optimum : Instance → ℚ, IsExactOptimizer optimum →
        Cslib.Complexity.NPHard (exactOptimizerDec optimum)

end WantedExt.Biology.Epidemiology.MeasurementSelectionSIRWanted
