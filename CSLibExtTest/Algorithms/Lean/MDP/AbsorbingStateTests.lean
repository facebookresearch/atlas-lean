/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AbsorbingState
public meta import CSLibExt.Algorithms.Lean.MDP.AbsorbingState
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# Absorbing-state MDP tests

Executed fixtures over `ℚ` (`MDP.absorbing` and the action values are defined over any ordered
field), on a three-state, two-action maintenance MDP with `γ = 9/10`. Policy values are computed
exactly by Gauss–Jordan elimination on `(I - γ P^π) V = r^π` and checked against their Bellman
equations; the optimal value is the largest of the eight deterministic policy values in each state
and is checked against the Bellman optimality equation. For every state `s` and every `u` on a
grid, the absorbing MDP is stochastic, and every policy, and the optimal value, has value `u` at
`s`. With `u` the optimal value at `s`, or a policy's value there, the absorbing MDP keeps that
value of the original MDP in every state, and no other `u` on the grid does. Moving `u` to `u'`
moves the optimal and the policy action values by exactly `|u - u'|` in the sup distance: at most
that everywhere, and that much at `s`. Each run throws on failure. Closed checks instantiate the
theorems over `ℝ`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

private abbrev St := Fin 3
private abbrev Ac := Fin 2

/-- States: good, worn, broken; actions: run, repair. -/
private meta def machine : MDP St Ac ℚ where
  reward := ![![3, 1], ![2, 0], ![-1, -4]]
  prob := ![![![1/2, 1/2, 0], ![1, 0, 0]],
    ![![0, 1/2, 1/2], ![3/4, 1/4, 0]],
    ![![0, 0, 1], ![1/2, 1/2, 0]]]

private meta def γm : ℚ := 9 / 10

private meta def states : List St := List.finRange 3

private meta def actions : List Ac := List.finRange 2

/-- The eight deterministic stationary policies: bit `t` of `k` is the action in state `t`. -/
private meta def policies : List (St → Ac) :=
  (List.range 8).map fun k t => if (k >>> t.val) % 2 = 0 then 0 else 1

private meta def showV {β : Type} (V : St → β) : List β := states.map V

/-- The sup distance on `St → ℚ`. -/
private meta def supDist (V W : St → ℚ) : ℚ :=
  states.foldl (fun m t => max m |V t - W t|) 0

/-- The sup distance on `St → Ac → ℚ`. -/
private meta def supDistQ (Q R : St → Ac → ℚ) : ℚ :=
  states.foldl (fun m t => actions.foldl (fun m a => max m |Q t a - R t a|) m) 0

/-- Solves `A x = b` exactly by Gauss–Jordan elimination without pivoting. The matrices
`I - γ P^π` solved here are strictly diagonally dominant by rows, so no pivot vanishes. -/
private meta def solve (A : St → St → ℚ) (b : St → ℚ) : St → ℚ := Id.run do
  let mut m : Array (Array ℚ) :=
    Array.ofFn fun i : St => (Array.ofFn fun j : St => A i j).push (b i)
  for c in [0:3] do
    let row := (m[c]!).map (· / (m[c]!)[c]!)
    m := m.set! c row
    for r in [0:3] do
      if r != c then
        let f := (m[r]!)[c]!
        m := m.set! r ((m[r]!).mapIdx fun j x => x - f * row[j]!)
  return fun i => (m[i.val]!)[3]!

/-- The value of `π` in `M`, solving its Bellman equation `(I - γ P^π) V = r^π`. -/
private meta def value (M : MDP St Ac ℚ) (π : St → Ac) : St → ℚ :=
  solve (fun t t' => (if t = t' then 1 else 0) - γm * M.prob t (π t) t') fun t => M.reward t (π t)

/-- The largest policy value in each state, the optimal value of `M`. -/
private meta def optimum (M : MDP St Ac ℚ) : St → ℚ :=
  fun t => policies.foldl (fun m π => max m (value M π t)) (value M (fun _ => 0) t)

/-- Values of `u` tried, besides the values of `machine` at the absorbing state. -/
private meta def grid : List ℚ := [-7, -1, 0, 1/3, 2, 11/2, 40]

-- The solver and the optimum are right on `machine`: each value solves its Bellman equation, the
-- optimum solves the Bellman optimality equation and is the value of a policy.
#eval do
  for π in policies do
    unless supDist (policyBellman machine γm π (value machine π)) (value machine π) == 0 do
      throw (IO.userError s!"policy {showV π}: value does not solve its Bellman equation")
  let V := optimum machine
  unless supDist (bellman machine γm V) V == 0 do
    throw (IO.userError "the optimum does not solve the Bellman optimality equation")
  unless policies.any fun π => supDist (value machine π) V == 0 do
    throw (IO.userError "no policy attains the optimum")
  IO.println s!"machine: V* = {showV V} solves T V = V; all 8 policy values solve their equations"

-- Item 1: the absorbing MDP is stochastic, and every policy (and the optimum) has value `u` at `s`.
#eval do
  let mut n := 0
  for s in states do
    let us := grid ++ optimum machine s :: policies.map fun π => value machine π s
    for u in us do
      let M := machine.absorbing γm s u
      for t in states do
        for a in actions do
          unless (states.map (M.prob t a)).sum == 1 && states.all (fun t' => 0 ≤ M.prob t a t') do
            throw (IO.userError s!"s = {s}, u = {u}: row ({t}, {a}) is not a distribution")
      for π in policies do
        let V := value M π
        unless supDist (policyBellman M γm π V) V == 0 do
          throw (IO.userError s!"s = {s}, u = {u}, policy {showV π}: Bellman equation fails")
        unless V s == u do
          throw (IO.userError s!"s = {s}, u = {u}, policy {showV π}: value {V s} at s")
        n := n + 1
      let V := optimum M
      unless supDist (bellman M γm V) V == 0 && V s == u do
        throw (IO.userError s!"s = {s}, u = {u}: optimum {showV V}")
  IO.println s!"absorbing MDPs are stochastic; {n} (state, u, policy) triples have value u at s"

-- Item 2: with `u` the value at `s`, the absorbing MDP keeps the values of `machine`; with any
-- other `u` on the grid it does not.
#eval do
  for s in states do
    let V := optimum machine
    unless supDist (optimum (machine.absorbing γm s (V s))) V == 0 do
      throw (IO.userError s!"s = {s}: the optimal value changes")
    for u in grid do
      if u != V s && supDist (optimum (machine.absorbing γm s u)) V == 0 then
        throw (IO.userError s!"s = {s}, u = {u}: the optimal value does not change")
    for π in policies do
      let W := value machine π
      unless supDist (value (machine.absorbing γm s (W s)) π) W == 0 do
        throw (IO.userError s!"s = {s}, policy {showV π}: its value changes")
      for u in grid do
        if u != W s && supDist (value (machine.absorbing γm s u) π) W == 0 then
          throw (IO.userError s!"s = {s}, u = {u}, policy {showV π}: its value does not change")
  IO.println "V* and every policy value are kept exactly for u = V(s), and for no other grid u"

-- Item 3: the optimal and the policy action values move by exactly `|u - u'|` in sup distance.
#eval do
  for s in states do
    for u in grid do
      for u' in grid do
        let M := machine.absorbing γm s u
        let M' := machine.absorbing γm s u'
        let d := supDistQ (qValue M γm (optimum M)) (qValue M' γm (optimum M'))
        unless d == |u - u'| do
          throw (IO.userError s!"s = {s}, u = {u}, u' = {u'}: optimal action values move {d}")
        for π in policies do
          let d := supDistQ (qValue M γm (value M π)) (qValue M' γm (value M' π))
          unless d == |u - u'| do
            throw (IO.userError s!"s = {s}, u = {u}, u' = {u'}, policy {showV π}: moved {d}")
  IO.println "optimal and policy action values move by exactly |u - u'| over the grid"

/-! Closed checks over `ℝ` -/

example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : St)
    (π : St → Ac) :
    policyValue (M.absorbing γ s 5) γ (hM.absorbing γ s 5) hγ0 hγ1 π s = 5 ∧
      optimalValue (M.absorbing γ s 5) γ (hM.absorbing γ s 5) hγ0 hγ1 s = 5 :=
  ⟨(absorbing_state_lemma hM hγ0 hγ1 s).1 5 π, optimalValue_absorbing_self hM hγ0 hγ1 s 5⟩

example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : St)
    (π : St → Ac) :
    optimalValue M γ hM hγ0 hγ1 =
        optimalValue (M.absorbing γ s (optimalValue M γ hM hγ0 hγ1 s)) γ (hM.absorbing γ s _)
          hγ0 hγ1 ∧
      policyValue M γ hM hγ0 hγ1 π =
        policyValue (M.absorbing γ s (policyValue M γ hM hγ0 hγ1 π s)) γ (hM.absorbing γ s _)
          hγ0 hγ1 π :=
  ⟨(absorbing_state_lemma hM hγ0 hγ1 s).2.1.1, (absorbing_state_lemma hM hγ0 hγ1 s).2.1.2 π⟩

example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s t : St)
    (a : Ac) (u u' : ℝ) :
    |qValue (M.absorbing γ s u) γ (optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1)
        t a -
      qValue (M.absorbing γ s u') γ
        (optimalValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1) t a| ≤ |u - u'| :=
  calc _ = dist _ _ := (Real.dist_eq _ _).symm
    _ ≤ _ := (dist_le_pi_dist _ _ a).trans (dist_le_pi_dist _ _ t)
    _ ≤ |u - u'| := (absorbing_state_lemma hM hγ0 hγ1 s).2.2.1 u u'

example (M : MDP St Ac ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s t : St)
    (a : Ac) (u u' : ℝ) (π : St → Ac) :
    |qValue (M.absorbing γ s u) γ (policyValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 π)
        t a -
      qValue (M.absorbing γ s u') γ
        (policyValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1 π) t a| ≤ |u - u'| :=
  calc _ = dist _ _ := (Real.dist_eq _ _).symm
    _ ≤ _ := (dist_le_pi_dist _ _ a).trans (dist_le_pi_dist _ _ t)
    _ ≤ |u - u'| := (absorbing_state_lemma hM hγ0 hγ1 s).2.2.2 u u' π

#print axioms MDP.Stochastic.absorbing
#print axioms policyValue_absorbing_self
#print axioms optimalValue_absorbing_self
#print axioms policyValue_absorbing_policyValue
#print axioms optimalValue_absorbing_optimalValue
#print axioms abs_policyValue_absorbing_sub_le
#print axioms abs_qValue_policyValue_absorbing_sub_le
#print axioms abs_qValue_optimalValue_absorbing_sub_le
#print axioms abs_optimalValue_absorbing_sub_le
#print axioms absorbing_state_lemma

end Cslib.Algorithms.Lean.MarkovDecision
