/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SimulationLemmaQ
public meta import CSLibExt.Algorithms.Lean.MDP.SimulationLemmaQ
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# Simulation lemma tests for action values

Executed fixtures over `ℚ`: the two models of the state-value simulation tests (rewards in
`[0, 1]`, `γ = 9/10`, same rewards, perturbed transitions). For six stochastic policies the run
checks exactly, on all six state-action pairs:

* `Q = (I - γ P^π)⁻¹ r` for the state-action matrix `P^π((s, a), (s', a')) = P(s' | s, a) π(a' | s')`
  (`stateActionKernel`), with `Q(s, a) = r(s, a) + γ ∑ s', P(s, a, s') V(s')` as in `stochQValue`;
* the simulation identity `Q - Q̂ = γ (I - γ P̂^π)⁻¹ (P - P̂) V` (`stochQValue_sub_stochQValue_eq`);
* the bound `|Q(s, a) - Q̂(s, a)| ≤ γ ε / (1 - γ)²` with `ε` the largest `ℓ¹` row error
  (`abs_stochQValue_sub_stochQValue_le`).

A negative control checks that the identity fails when `P̂^π` is replaced by `P^π`, so the exact
comparison can fail. The run throws on any failure. Closed checks instantiate the theorems.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

private abbrev St := Fin 3
private abbrev Ac := Fin 2

private meta def rewardQ : St → Ac → ℚ := fun s a => (![![3, 1], ![2, 0], ![-1, -4]] s a + 4) / 7

private meta def model : MDP St Ac ℚ where
  reward := rewardQ
  prob := ![![![1/2, 1/2, 0], ![1, 0, 0]],
    ![![0, 1/2, 1/2], ![3/4, 1/4, 0]],
    ![![0, 0, 1], ![1/2, 1/2, 0]]]

private meta def model' : MDP St Ac ℚ where
  reward := rewardQ
  prob := ![![![2/5, 1/2, 1/10], ![9/10, 1/10, 0]],
    ![![1/10, 1/2, 2/5], ![3/4, 1/5, 1/20]],
    ![![0, 1/10, 9/10], ![1/2, 2/5, 1/10]]]

private meta def γm : ℚ := 9 / 10
private meta def sts : List St := List.finRange 3
private meta def acs : List Ac := List.finRange 2
private meta def sas : List (St × Ac) := sts.flatMap fun s => acs.map fun a => (s, a)
private meta def sumS (f : St → ℚ) : ℚ := sts.foldl (fun x s => x + f s) 0
private meta def sumA (f : Ac → ℚ) : ℚ := acs.foldl (fun x a => x + f a) 0

/-- Solve `(I - γ K) x = b` exactly by Gauss-Jordan elimination over the index list `ix`.
Preconditions (met by the stochastic fixtures below): `ix` has distinct entries and `I - γ K`
is nonsingular. On a missing pivot the result is unspecified. -/
private meta def solveOn {ι : Type} [DecidableEq ι] (ix : List ι) (K : ι → ι → ℚ) (b : ι → ℚ) :
    ι → ℚ := Id.run do
  let n := ix.length
  let arr := ix.toArray
  let mut m : Array (Array ℚ) := arr.map fun i =>
    (arr.map fun j => (if i = j then 1 else 0) - γm * K i j).push (b i)
  for c in [0:n] do
    let some p := (List.range' c (n - c)).find? (fun r => ((m.getD r #[]).getD c 0) != 0)
      | pure ()
    let tmp := m.getD c #[]
    m := (m.set! c (m.getD p #[])).set! p tmp
    let pivot := ((m.getD c #[]).getD c 0)
    m := m.set! c ((m.getD c #[]).map (· / pivot))
    for r in [0:n] do
      if r != c then
        let f := ((m.getD r #[]).getD c 0)
        m := m.set! r (((m.getD r #[]).zip (m.getD c #[])).map fun (x, y) => x - f * y)
  let t := (List.range n).map fun i => ((m.getD i #[]).getD n 0)
  return fun x => ((ix.zip t).lookup x).getD 0

private meta def kernel (N : MDP St Ac ℚ) (σ : St → Ac → ℚ) (s s' : St) : ℚ :=
  sumA fun a => σ s a * N.prob s a s'

private meta def saKernel (N : MDP St Ac ℚ) (σ : St → Ac → ℚ) (p q : St × Ac) : ℚ :=
  N.prob p.1 p.2 q.1 * σ q.1 q.2

private meta def value (N : MDP St Ac ℚ) (σ : St → Ac → ℚ) : St → ℚ :=
  solveOn sts (kernel N σ) fun s => sumA fun a => σ s a * N.reward s a

private meta def qval (N : MDP St Ac ℚ) (σ : St → Ac → ℚ) (p : St × Ac) : ℚ :=
  N.reward p.1 p.2 + γm * sumS fun s' => N.prob p.1 p.2 s' * value N σ s'

private meta def dirac (π : St → Ac) : St → Ac → ℚ := fun s a => if a = π s then 1 else 0

private meta def policies : List (St → Ac → ℚ) :=
  [dirac ![0, 0, 0], dirac ![0, 1, 1], dirac ![1, 0, 1],
    fun _ _ => 1 / 2, ![![1/3, 2/3], ![1/4, 3/4], ![1, 0]], ![![0, 1], ![5/6, 1/6], ![1/2, 1/2]]]

#eval do
  let ε := sts.foldl (fun m s => acs.foldl (fun m a =>
    max m (sumS fun s' => |model.prob s a s' - model'.prob s a s'|)) m) 0
  let mut checks := 0
  let mut controlFailures := 0
  for (σ : St → Ac → ℚ) in policies do
    let V := value model σ
    let Qsa := solveOn sas (saKernel model σ) fun p => model.reward p.1 p.2
    let c : St × Ac → ℚ := fun p =>
      sumS fun s' => (model.prob p.1 p.2 s' - model'.prob p.1 p.2 s') * V s'
    let D := solveOn sas (saKernel model' σ) c
    let Dwrong := solveOn sas (saKernel model σ) c
    for p in sas do
      unless Qsa p == qval model σ p do throw (IO.userError "state-action resolvent fails")
      let gap := qval model σ p - qval model' σ p
      unless gap == γm * D p do throw (IO.userError "simulation identity fails")
      unless |gap| ≤ γm * ε / (1 - γm) ^ 2 do throw (IO.userError "action-value bound fails")
      if gap != γm * Dwrong p then controlFailures := controlFailures + 1
      checks := checks + 1
  unless controlFailures > 0 do throw (IO.userError "negative control did not fail")
  IO.println s!"Q-form simulation lemma: {checks} exact checks passed (ε = {ε}); \
    negative control failed on {controlFailures} pairs"

/-! Closed checks over `ℝ` -/

example {M M' : MDP St Ac ℝ} {γ : ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : M.reward = M'.reward) (π : StochasticPolicy St Ac) (s : St) (a : Ac) :
    stochQValue hM hγ0 hγ1 π s a - stochQValue hM' hγ0 hγ1 π s a =
      γ * mrpValue (stateActionKernel M' π) (stateActionKernel_mem hM' π) hγ0 hγ1 (fun p =>
        ∑ s', (M.prob p.1 p.2 s' - M'.prob p.1 p.2 s') * stochValue M γ hM hγ0 hγ1 π s') (s, a) :=
  congrFun (stochQValue_sub_stochQValue_eq hM hM' hγ0 hγ1 hr π) (s, a)

example {M M' : MDP St Ac ℝ} {γ : ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : M.reward = M'.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (hε : ∀ s a, ∑ s', |M.prob s a s' - M'.prob s a s'| ≤ 1 / 10)
    (π : StochasticPolicy St Ac) (s : St) (a : Ac) :
    |stochQValue hM hγ0 hγ1 π s a - stochQValue hM' hγ0 hγ1 π s a| ≤
      γ * (1 / 10) / (1 - γ) ^ 2 :=
  abs_stochQValue_sub_stochQValue_le hM hM' hγ0 hγ1 hr hr01 hε π s a

#print axioms stateActionKernel_mem
#print axioms stochQValue_sub_stochQValue_eq
#print axioms abs_stochQValue_sub_stochQValue_le

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
