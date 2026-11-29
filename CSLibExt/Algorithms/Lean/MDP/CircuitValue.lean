/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Algorithms.Lean.MDP.MarkovPolicy

/-!
# Finite-horizon MDPs evaluate monotone circuits

Papadimitriou and Tsitsiklis reduce the circuit value problem to the finite-horizon Markov
decision problem (PT87, Theorem 1). Their circuits have constant inputs and and/or gates with
exactly two references to earlier gates, and no negation: the monotone circuit value problem.
Here a circuit is a well-formed (`WellFormedCircuit`) monotone (`IsMonotoneCircuit`) list of
`ACGate`s whose and/or gates have exactly two references (`IsFanInTwo`); its inputs are given by an
assignment `x`, and its value is the last entry of `circuitEval C x`.

The MDP `ptMDP C x` is PT87's construction in reward form (reward = - cost). It has one state per
gate and a sink state `none` (PT87's `q`):
* an input gate `i` earns reward `-1` if `x i` is false and `0` otherwise, then moves to the sink;
* an or gate is a decision node: action `false` moves to its first reference, `true` to its second;
* an and gate is a chance node: it moves to each of its two references with probability `1/2`;
* the sink is absorbing with reward `0`.
The start state `ptStart C` is the last gate. The action set is `Bool` at every state; away from
or gates both actions behave the same (PT87 has a single decision there).

## Main results

* `ptMDP_stochastic`: the construction is a stochastic MDP.
* `valueIteration_ptMDP_nonpos`: the undiscounted value iterates from `0` are nonpositive (costs
  are nonnegative).
* `pt87_finiteHorizon_iff`: for every horizon `T ≥ |C|`, the optimal undiscounted `T`-stage value
  from the last gate is `≥ 0` iff the circuit is true. This is PT87's threshold "the optimum
  expected cost is 0 or less iff the value of C was true": non-strict, at `0`.
* `pt87_finiteHorizon_policy_iff`: the same statement for the `T`-stage value of some Markov policy
  (`nStageValue`), PT87's policy class.

Values are Bellman-defined (`valueIteration`, `nStageValue`) with discount `γ = 1`. A `T`-stage
value here collects `T` rewards, while PT87's cost sum over `t = 0, …, T` collects `T + 1`; the
results hold for every `T ≥ |C|`, which covers both conventions (PT87 takes `T = |C|`).

The discounted and average-cost cases of PT87 Theorem 1, the log-space computability of the
construction, and P-hardness itself are not treated here.

## References

* C. H. Papadimitriou and J. N. Tsitsiklis, *The complexity of Markov decision processes*,
  Mathematics of Operations Research 12(3) (1987), 441-450: p. 444 (the circuit value problem, the
  MDP model and Theorem 1) and p. 445 (the proof for the finite-horizon case).
* M. L. Littman, T. L. Dean and L. P. Kaelbling, *On the complexity of solving Markov decision
  problems*, UAI 1995 (a summary of the result).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.CircuitValue

open Cslib.Complexity.Classes

/-- **Fan-in exactly two.** Every and gate and every or gate of the flat circuit `C` has exactly
two references, as in PT87's triples `(a_i, b_i, c_i)` (compare `IsFanInLeTwo`). -/
def IsFanInTwo {n : ℕ} (C : List (ACGate n)) : Prop :=
  ∀ g ∈ C, match g with
    | .andGate l => l.length = 2
    | .orGate l => l.length = 2
    | _ => True

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Indicator of gate number `k` among the states of `ptMDP`; the sink `none` is no gate. -/
def atIdx {m : ℕ} (k : ℕ) : Option (Fin m) → K
  | some j => if j.val = k then 1 else 0
  | none => 0

/-- Indicator of the sink state `none` of `ptMDP`. -/
def atSink {m : ℕ} : Option (Fin m) → K
  | some _ => 0
  | none => 1

/-- **The PT87 MDP of a circuit** (PT87, p. 445), in reward form (reward = - cost). The states are
the gates of `C` and the sink `none`. An input gate `var i` earns `-1` if `x i` is false and `0`
otherwise, and moves to the sink. An or gate earns `0` and moves to its first reference under
action `false` and to its second under action `true`. An and gate earns `0` and moves to each of
its two references with probability `1/2`. The sink is absorbing with reward `0`. Constant, not
and mod gates (excluded by `IsMonotoneCircuit`) behave like the sink. -/
def ptMDP {n : ℕ} (C : List (ACGate n)) (x : Fin n → Bool) :
    MDP (Option (Fin C.length)) Bool K where
  reward
    | none, _ => 0
    | some j, _ => match C[j] with
      | .var i => if x i then 0 else -1
      | _ => 0
  prob
    | none, _, s' => atSink s'
    | some j, a, s' => match C[j] with
      | .orGate l => atIdx (if a then l.getD 1 0 else l.getD 0 0) s'
      | .andGate l => (1 / 2 : K) * atIdx (l.getD 0 0) s' + (1 / 2 : K) * atIdx (l.getD 1 0) s'
      | _ => atSink s'

/-- **Start state**: the last gate of a nonempty circuit (PT87: the initial state is the last
gate). -/
def ptStart {n : ℕ} (C : List (ACGate n)) (hne : C ≠ []) : Option (Fin C.length) :=
  some ⟨C.length - 1, by
    have := List.length_pos_of_ne_nil hne
    omega⟩

variable {n : ℕ} (C : List (ACGate n)) (x : Fin n → Bool)

private theorem pt87_a_atSink_nonneg {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}
    (s' : Option (Fin m)) : 0 ≤ atSink (K := K) s' := by
  cases s' with
  | none =>
    simp [atSink]
  | some _ =>
    simp [atSink]

private theorem pt87_a_atIdx_nonneg {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ} (k : ℕ)
    (s' : Option (Fin m)) : 0 ≤ atIdx (K := K) k s' := by
  cases s' with
  | none =>
    simp [atIdx]
  | some j =>
    simp only [atIdx]
    split
    · simp
    · simp

private theorem pt87_a_atSink_sum {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ} :
    ∑ s' : Option (Fin m), atSink (K := K) s' = 1 := by
  rw [Fintype.sum_option]
  simp [atSink]

private theorem pt87_a_atIdx_sum {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ} (k : ℕ)
    (hk : k < m) :
    ∑ s' : Option (Fin m), atIdx (K := K) k s' = 1 := by
  rw [Fintype.sum_option]
  simp only [atIdx]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have hne : b.val ≠ k := by
      intro heq
      apply hb
      exact Fin.ext heq
    simp [hne]
  · simp

private theorem pt87_a_prob_nonneg {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (C : List (ACGate n)) (x : Fin n → Bool)
    (s : Option (Fin C.length)) (a : Bool)
    (s' : Option (Fin C.length)) :
    0 ≤ (ptMDP (K := K) C x).prob s a s' := by
  cases s with
  | none =>
    simp only [ptMDP]
    exact pt87_a_atSink_nonneg s'
  | some j =>
    cases hc : C[j] with
    | var i =>
      simp only [ptMDP, hc]
      exact pt87_a_atSink_nonneg s'
    | const b =>
      simp only [ptMDP, hc]
      exact pt87_a_atSink_nonneg s'
    | notGate a0 =>
      simp only [ptMDP, hc]
      exact pt87_a_atSink_nonneg s'
    | andGate l =>
      simp only [ptMDP, hc]
      have hhalf : 0 ≤ (1 / 2 : K) := by positivity
      have h0 : 0 ≤ atIdx (K := K) (l.getD 0 0) s' :=
        pt87_a_atIdx_nonneg _ s'
      have h1 : 0 ≤ atIdx (K := K) (l.getD 1 0) s' :=
        pt87_a_atIdx_nonneg _ s'
      exact add_nonneg (mul_nonneg hhalf h0) (mul_nonneg hhalf h1)
    | orGate l =>
      simp only [ptMDP, hc]
      exact pt87_a_atIdx_nonneg _ s'
    | modGate m0 l =>
      simp only [ptMDP, hc]
      exact pt87_a_atSink_nonneg s'

private theorem pt87_a_gateIdx_lt {n : ℕ} (C : List (ACGate n))
    (hwf : WellFormedCircuit C) (h2 : IsFanInTwo C)
    (j : Fin C.length) (l : List ℕ)
    (hc : C[j] = ACGate.orGate l ∨ C[j] = ACGate.andGate l)
    (i : ℕ) (hi : i < 2) : l.getD i 0 < C.length := by
  have hmem : C[j] ∈ C := List.getElem_mem j.isLt
  have hlen : l.length = 2 := by
    cases hc with
    | inl hor =>
      have h := h2 (C[j]) hmem
      simp only [hor] at h
      exact h
    | inr hand =>
      have h := h2 (C[j]) hmem
      simp only [hand] at h
      exact h
  have hi_len : i < l.length := by omega
  have hmem_get : l[i]'hi_len ∈ l := List.getElem_mem hi_len
  have heq : l[i]'hi_len = l.getD i 0 := List.getElem_eq_getD 0
  have hmem_l : l.getD i 0 ∈ l := by
    rw [← heq]
    exact hmem_get
  have hc' : C[j.val]'j.isLt = ACGate.orGate l ∨
      C[j.val]'j.isLt = ACGate.andGate l := hc
  have hgate : gateInputs (C[j.val]'j.isLt) = l := by
    cases hc' with
    | inl hor =>
      simp [hor, gateInputs]
    | inr hand =>
      simp [hand, gateInputs]
  have hmem_gate : l.getD i 0 ∈ gateInputs (C[j.val]'j.isLt) := by
    rw [hgate]
    exact hmem_l
  have hlt : l.getD i 0 < j.val := hwf j.val j.isLt _ hmem_gate
  exact Nat.lt_trans hlt j.isLt

/-- **The construction is stochastic**: for a well-formed circuit whose and/or gates have exactly
two references, every transition row of `ptMDP C x` is a probability distribution. -/
theorem ptMDP_stochastic (hwf : WellFormedCircuit C) (h2 : IsFanInTwo C) :
    (ptMDP (K := K) C x).Stochastic := by
  constructor
  · intro s a s'
    exact pt87_a_prob_nonneg C x s a s'
  · intro s a
    cases s with
    | none =>
      simp only [ptMDP]
      exact pt87_a_atSink_sum
    | some j =>
      cases hc : C[j] with
      | var i =>
        simp only [ptMDP, hc]
        exact pt87_a_atSink_sum
      | const b =>
        simp only [ptMDP, hc]
        exact pt87_a_atSink_sum
      | notGate a0 =>
        simp only [ptMDP, hc]
        exact pt87_a_atSink_sum
      | andGate l =>
        simp only [ptMDP, hc]
        have hk0 : l.getD 0 0 < C.length :=
          pt87_a_gateIdx_lt C hwf h2 j l (Or.inr hc) 0 (by omega)
        have hk1 : l.getD 1 0 < C.length :=
          pt87_a_gateIdx_lt C hwf h2 j l (Or.inr hc) 1 (by omega)
        have h0 := pt87_a_atIdx_sum (K := K) (l.getD 0 0) hk0
        have h1 := pt87_a_atIdx_sum (K := K) (l.getD 1 0) hk1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [h0, h1, mul_one]
        exact add_halves 1
      | orGate l =>
        simp only [ptMDP, hc]
        have hk : (if a then l.getD 1 0 else l.getD 0 0) < C.length := by
          cases a
          · exact pt87_a_gateIdx_lt C hwf h2 j l (Or.inl hc) 0
              (by omega)
          · exact pt87_a_gateIdx_lt C hwf h2 j l (Or.inl hc) 1
              (by omega)
        exact pt87_a_atIdx_sum _ hk
      | modGate m0 l =>
        simp only [ptMDP, hc]
        exact pt87_a_atSink_sum

private theorem pt87_a_reward_nonpos {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (C : List (ACGate n)) (x : Fin n → Bool)
    (s : Option (Fin C.length)) (a : Bool) :
    (ptMDP (K := K) C x).reward s a ≤ 0 := by
  cases s with
  | none =>
    simp [ptMDP]
  | some j =>
    cases hc : C[j] with
    | var i =>
      simp only [ptMDP, hc]
      cases x i <;> simp
    | const b =>
      simp only [ptMDP, hc]
      simp
    | notGate a0 =>
      simp only [ptMDP, hc]
      simp
    | andGate l =>
      simp only [ptMDP, hc]
      simp
    | orGate l =>
      simp only [ptMDP, hc]
      simp
    | modGate m0 l =>
      simp only [ptMDP, hc]
      simp

/-- **Values are nonpositive**: every undiscounted value iterate of `ptMDP C x` from the zero
terminal value is `≤ 0`, since every reward is `≤ 0`. So the threshold `0 ≤ V` means `V = 0`. -/
theorem valueIteration_ptMDP_nonpos (T : ℕ) (s : Option (Fin C.length)) :
    valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0) s ≤ 0 := by
  induction T generalizing s with
  | zero =>
    simp [valueIteration]
  | succ T ih =>
    have hiter : valueIteration (ptMDP (K := K) C x) 1 (T + 1)
        (fun _ => 0) s =
        bellman (ptMDP (K := K) C x) 1
          (valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0))
          s := by
      simp [valueIteration, Function.iterate_succ_apply']
    rw [hiter]
    simp only [bellman]
    apply Finset.sup'_le
    intro a _
    simp only [qValue]
    have hrew : (ptMDP (K := K) C x).reward s a ≤ 0 :=
      pt87_a_reward_nonpos C x s a
    have hsum : ∑ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob s a s' *
          valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0)
            s' ≤ 0 := by
      apply Finset.sum_nonpos
      intro s' _
      have hprob : 0 ≤ (ptMDP (K := K) C x).prob s a s' :=
        pt87_a_prob_nonneg C x s a s'
      have hval : valueIteration (ptMDP (K := K) C x) 1 T
          (fun _ => 0) s' ≤ 0 := ih s'
      exact mul_nonpos_of_nonneg_of_nonpos hprob hval
    have hgam : (1 : K) * ∑ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob s a s' *
          valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0)
            s' ≤ 0 := by
      rw [one_mul]
      exact hsum
    exact add_nonpos hrew hgam

private theorem pt87_b1_evalLen {n : ℕ} (C : List (ACGate n))
    (x : Fin n → Bool) :
    (circuitEval C x).length = C.length := by
  unfold circuitEval
  have h : ∀ (l : List (ACGate n)) (vs : List Bool),
      (l.foldl (fun vs g => vs ++ [gateValue vs x g]) vs).length =
      vs.length + l.length := by
    intro l vs
    induction l generalizing vs with
    | nil => simp
    | cons hd tl ih => simp [ih]; omega
  simp [h]

private theorem pt87_b1_viSucc {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (C : List (ACGate n))
    (x : Fin n → Bool) (N : ℕ) (V : Option (Fin C.length) → K) :
    valueIteration (ptMDP (K := K) C x) 1 (N + 1) V =
      bellman (ptMDP (K := K) C x) 1
        (valueIteration (ptMDP (K := K) C x) 1 N V) := by
  unfold valueIteration
  rw [Function.iterate_succ_apply']

private theorem pt87_b1_sink {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (C : List (ACGate n))
    (x : Fin n → Bool) (T : ℕ) :
    valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0) none = 0 := by
  induction T with
  | zero =>
    simp [valueIteration]
  | succ T ih =>
    change valueIteration (ptMDP (K := K) C x) 1 (T + 1)
      (fun _ => 0) none = 0
    have hsum : ∑ s' : Option (Fin C.length),
        atSink s' *
          valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0) s' =
        valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0) none := by
      rw [Fintype.sum_option]
      simp [atSink]
    have hq : ∀ a : Bool,
        qValue (ptMDP (K := K) C x) 1
          (valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0))
          none a = 0 := by
      intro a
      have hr : (ptMDP (K := K) C x).reward none a = 0 := by
        simp [ptMDP]
      have hp : ∀ s' : Option (Fin C.length),
          (ptMDP (K := K) C x).prob none a s' = atSink s' := by
        intro s'
        simp [ptMDP]
      unfold qValue
      simp [hr, hp, hsum, ih]
    have hbell : bellman (ptMDP (K := K) C x) 1
        (valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0))
        none = 0 := by
      unfold bellman
      apply le_antisymm
      · apply Finset.sup'_le
        intro a _
        simp [hq a]
      · have hle : qValue (ptMDP (K := K) C x) 1
            (valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0))
            none false ≤
            Finset.univ.sup' Finset.univ_nonempty
              (qValue (ptMDP (K := K) C x) 1
                (valueIteration (ptMDP (K := K) C x) 1 T
                  (fun _ => 0)) none) := by
          apply Finset.le_sup'
          exact Finset.mem_univ false
        rw [hq false] at hle
        exact hle
    simp [pt87_b1_viSucc, hbell]

private theorem pt87_b1_getMem {α : Type*} (l : List α) (j : ℕ)
    (hj : j < l.length) : l[j]'hj ∈ l := by
  simp

private theorem pt87_b1_lenTwo (l : List ℕ) (hlen : l.length = 2) :
    ∃ r0 r1, l = [r0, r1] := by
  revert hlen
  cases l with
  | nil =>
    intro hlen
    simp at hlen
  | cons r0 tl =>
    cases tl with
    | nil =>
      intro hlen
      simp at hlen
    | cons r1 rest =>
      cases rest with
      | nil =>
        intro _
        exact ⟨r0, r1, rfl⟩
      | cons r2 rest' =>
        intro hlen
        simp at hlen

private theorem pt87_b1_atSinkSum {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} (V : Option (Fin m) → K) :
    ∑ s' : Option (Fin m), atSink s' * V s' = V none := by
  rw [Fintype.sum_option]
  simp [atSink]

private theorem pt87_b1_atIdxSum {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} (V : Option (Fin m) → K)
    (k : ℕ) (hk : k < m) :
    ∑ s' : Option (Fin m), atIdx k s' * V s' =
      V (some ⟨k, hk⟩) := by
  rw [Fintype.sum_option]
  have h1 : ∀ b ∈ (Finset.univ : Finset (Fin m)),
      b ≠ ⟨k, hk⟩ →
      atIdx k (some b) * V (some b) = 0 := by
    intro b _ hb
    have hne : b.val ≠ k := by
      intro h
      apply hb
      exact Fin.val_injective h
    simp [atIdx, hne]
  have hsum : ∑ j : Fin m, atIdx k (some j) * V (some j) =
      V (some ⟨k, hk⟩) := by
    have hnot : (⟨k, hk⟩ : Fin m) ∉ Finset.univ →
        atIdx k (some ⟨k, hk⟩) * V (some ⟨k, hk⟩) = 0 := by
      intro hcontra
      exact False.elim (hcontra (Finset.mem_univ _))
    have hone := Finset.sum_eq_single (⟨k, hk⟩ : Fin m) h1 hnot
    simpa [atIdx] using hone
  rw [hsum]
  simp [atIdx]

private theorem pt87_b1c1_evalLen {n : ℕ} (C : List (ACGate n))
    (x : Fin n → Bool) :
    (circuitEval C x).length = C.length :=
  pt87_b1_evalLen C x

private theorem pt87_b1c1_foldlPrefix {n : ℕ} (x : Fin n → Bool)
    (vs : List Bool) (l : List (ACGate n)) :
    ∃ s, l.foldl (fun vs g => vs ++ [gateValue vs x g]) vs
      = vs ++ s := by
  induction l generalizing vs with
  | nil => exact ⟨[], by simp⟩
  | cons g tl ih =>
    obtain ⟨s, hs⟩ := ih (vs ++ [gateValue vs x g])
    exact ⟨[gateValue vs x g] ++ s, by simp [hs]⟩

private theorem pt87_b1c1_foldlLen {n : ℕ} (x : Fin n → Bool)
    (vs : List Bool) (l : List (ACGate n)) :
    (l.foldl (fun vs g => vs ++ [gateValue vs x g]) vs).length
      = vs.length + l.length := by
  induction l generalizing vs with
  | nil => simp
  | cons hd tl ih => simp [ih]; omega

private theorem pt87_b1c1_evalSnoc {n : ℕ} (C : List (ACGate n))
    (x : Fin n → Bool) (g : ACGate n) :
    circuitEval (C ++ [g]) x =
      circuitEval C x ++ [gateValue (circuitEval C x) x g] := by
  unfold circuitEval
  rw [List.foldl_append]
  simp

private theorem pt87_b1c1_evalTake {n : ℕ} (C : List (ACGate n))
    (x : Fin n → Bool) (j : ℕ) (hj : j ≤ C.length) :
    circuitEval (C.take j) x = (circuitEval C x).take j := by
  have hsplit : C = C.take j ++ C.drop j :=
    (List.take_append_drop j C).symm
  have hlen : (circuitEval (C.take j) x).length = j := by
    rw [pt87_b1_evalLen, List.length_take, Nat.min_eq_left hj]
  obtain ⟨s, hs⟩ :=
    pt87_b1c1_foldlPrefix x (circuitEval (C.take j) x) (C.drop j)
  have hfold : circuitEval C x = circuitEval (C.take j) x ++ s := by
    have e1 : circuitEval C x =
        (C.drop j).foldl (fun vs g => vs ++ [gateValue vs x g])
          (circuitEval (C.take j) x) := by
      conv_lhs => rw [hsplit]
      unfold circuitEval
      rw [List.foldl_append]
    rw [e1, hs]
  have htake : ∀ p : List Bool, p.length = j → (p ++ s).take j = p := by
    intro p hp
    rw [← hp]
    exact List.take_left
  rw [hfold]
  exact (htake _ hlen).symm

private theorem pt87_b1c1_evalGet {n : ℕ} (C : List (ACGate n))
    (x : Fin n → Bool) (j : ℕ) (hj : j < C.length) :
    (circuitEval C x)[j]'(by rw [pt87_b1_evalLen]; exact hj) =
      gateValue (circuitEval (C.take j) x) x (C[j]'hj) := by
  have hj1 : j + 1 ≤ C.length := by omega
  have hlen : (circuitEval (C.take j) x).length = j := by
    rw [pt87_b1_evalLen, List.length_take,
      Nat.min_eq_left (by omega : j ≤ C.length)]
  have htakeLen : (C.take j).length = j := by
    rw [List.length_take, Nat.min_eq_left (by omega : j ≤ C.length)]
  have htakeLen1 : (C.take (j + 1)).length = j + 1 := by
    rw [List.length_take, Nat.min_eq_left hj1]
  have hsplit : C.take (j + 1) = C.take j ++ [C[j]'hj] := by
    apply List.ext_getElem
    · simp [htakeLen1]
    · intro i h1 h2
      by_cases hij : i < j
      · have hlt : i < (C.take j).length := by
          rw [htakeLen]
          exact hij
        rw [List.getElem_take, List.getElem_append_left hlt,
          List.getElem_take]
      · have hi1 : i < j + 1 := by rw [htakeLen1] at h1; exact h1
        have hij' : j = i := by omega
        subst hij'
        have hle : (C.take j).length ≤ j := by rw [htakeLen]
        simp only [List.getElem_take, List.getElem_append_right hle,
          htakeLen, Nat.sub_self, List.getElem_cons_zero]
  have htake := pt87_b1c1_evalTake C x (j + 1) hj1
  rw [hsplit, pt87_b1c1_evalSnoc] at htake
  have hle : (circuitEval (C.take j) x).length ≤ j := by rw [hlen]
  have hget : ((circuitEval C x).take (j + 1))[j]'(by
        rw [List.length_take, pt87_b1_evalLen, Nat.min_eq_left hj1]
        omega) =
      (circuitEval C x)[j]'(by rw [pt87_b1_evalLen]; exact hj) :=
    List.getElem_take
  have hmid : ((circuitEval C x).take (j + 1))[j]'(by
        rw [List.length_take, pt87_b1_evalLen, Nat.min_eq_left hj1]
        omega) =
      gateValue (circuitEval (C.take j) x) x (C[j]'hj) := by
    simp only [← htake, List.getElem_append_right hle, hlen, Nat.sub_self,
      List.getElem_cons_zero]
  exact hget.symm.trans hmid

private theorem pt87_b1c2_varStep {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (C : List (ACGate n)) (x : Fin n → Bool) (j : Fin C.length)
    (i : Fin n) (hc : C[j] = ACGate.var i) (N : ℕ)
    (V : Option (Fin C.length) → K) :
    valueIteration (ptMDP (K := K) C x) 1 (N + 1) V (some j) =
      (if x i then (0 : K) else (-1 : K)) +
        valueIteration (ptMDP (K := K) C x) 1 N V none := by
  have hq : ∀ a : Bool, qValue (ptMDP (K := K) C x) 1
      (valueIteration (ptMDP (K := K) C x) 1 N V) (some j) a =
      (if x i then (0 : K) else (-1 : K)) +
        valueIteration (ptMDP (K := K) C x) 1 N V none := by
    intro a
    have hr : (ptMDP (K := K) C x).reward (some j) a =
        (if x i then (0 : K) else (-1 : K)) := by
      simp only [ptMDP, hc]
    have hp : ∀ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob (some j) a s' = atSink s' := by
      intro s'
      simp only [ptMDP, hc]
    simp only [qValue]
    rw [hr]
    have hsum : ∑ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob (some j) a s' *
          valueIteration (ptMDP (K := K) C x) 1 N V s' =
        valueIteration (ptMDP (K := K) C x) 1 N V none := by
      simp only [hp]
      exact pt87_b1_atSinkSum _
    rw [hsum, one_mul]
  rw [pt87_b1_viSucc]
  simp only [bellman]
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    simp [hq a]
  · have hle : qValue (ptMDP (K := K) C x) 1
        (valueIteration (ptMDP (K := K) C x) 1 N V) (some j)
        false ≤
        Finset.univ.sup' Finset.univ_nonempty
          (qValue (ptMDP (K := K) C x) 1
            (valueIteration (ptMDP (K := K) C x) 1 N V)
            (some j)) := by
      apply Finset.le_sup'
      exact Finset.mem_univ false
    rw [hq false] at hle
    exact hle

private theorem pt87_b1c2_orStep {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (C : List (ACGate n)) (x : Fin n → Bool) (j : Fin C.length)
    (l : List ℕ) (hc : C[j] = ACGate.orGate l)
    (hk0 : l.getD 0 0 < C.length) (hk1 : l.getD 1 0 < C.length)
    (N : ℕ) (V : Option (Fin C.length) → K) :
    valueIteration (ptMDP (K := K) C x) 1 (N + 1) V (some j) =
      max (valueIteration (ptMDP (K := K) C x) 1 N V
          (some ⟨l.getD 0 0, hk0⟩))
        (valueIteration (ptMDP (K := K) C x) 1 N V
          (some ⟨l.getD 1 0, hk1⟩)) := by
  have hqf : qValue (ptMDP (K := K) C x) 1
      (valueIteration (ptMDP (K := K) C x) 1 N V) (some j)
      false =
      valueIteration (ptMDP (K := K) C x) 1 N V
        (some ⟨l.getD 0 0, hk0⟩) := by
    have hr : (ptMDP (K := K) C x).reward (some j) false = 0 := by
      simp only [ptMDP, hc]
    have hp : ∀ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob (some j) false s' =
          atIdx (l.getD 0 0) s' := by
      intro s'
      have hif : (if false then l.getD 1 0 else l.getD 0 0) =
          l.getD 0 0 := by simp
      simp only [ptMDP, hc, hif]
    simp only [qValue]
    rw [hr]
    have hsum : ∑ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob (some j) false s' *
          valueIteration (ptMDP (K := K) C x) 1 N V s' =
        valueIteration (ptMDP (K := K) C x) 1 N V
          (some ⟨l.getD 0 0, hk0⟩) := by
      simp only [hp]
      exact pt87_b1_atIdxSum _ _ hk0
    rw [hsum, zero_add, one_mul]
  have hqt : qValue (ptMDP (K := K) C x) 1
      (valueIteration (ptMDP (K := K) C x) 1 N V) (some j)
      true =
      valueIteration (ptMDP (K := K) C x) 1 N V
        (some ⟨l.getD 1 0, hk1⟩) := by
    have hr : (ptMDP (K := K) C x).reward (some j) true = 0 := by
      simp only [ptMDP, hc]
    have hp : ∀ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob (some j) true s' =
          atIdx (l.getD 1 0) s' := by
      intro s'
      simp only [ptMDP, hc]
      simp
    simp only [qValue]
    rw [hr]
    have hsum : ∑ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob (some j) true s' *
          valueIteration (ptMDP (K := K) C x) 1 N V s' =
        valueIteration (ptMDP (K := K) C x) 1 N V
          (some ⟨l.getD 1 0, hk1⟩) := by
      simp only [hp]
      exact pt87_b1_atIdxSum _ _ hk1
    rw [hsum, zero_add, one_mul]
  rw [pt87_b1_viSucc]
  simp only [bellman]
  apply le_antisymm
  · apply Finset.sup'_le
    intro b _
    cases b
    · rw [hqf]
      exact le_max_left _ _
    · rw [hqt]
      exact le_max_right _ _
  · apply max_le
    · have hle : qValue (ptMDP (K := K) C x) 1
          (valueIteration (ptMDP (K := K) C x) 1 N V) (some j)
          false ≤
          Finset.univ.sup' Finset.univ_nonempty
            (qValue (ptMDP (K := K) C x) 1
              (valueIteration (ptMDP (K := K) C x) 1 N V)
              (some j)) := by
        apply Finset.le_sup'
        exact Finset.mem_univ false
      rw [hqf] at hle
      exact hle
    · have hle : qValue (ptMDP (K := K) C x) 1
          (valueIteration (ptMDP (K := K) C x) 1 N V) (some j)
          true ≤
          Finset.univ.sup' Finset.univ_nonempty
            (qValue (ptMDP (K := K) C x) 1
              (valueIteration (ptMDP (K := K) C x) 1 N V)
              (some j)) := by
        apply Finset.le_sup'
        exact Finset.mem_univ true
      rw [hqt] at hle
      exact hle

private theorem pt87_b1c2_andStep {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (C : List (ACGate n)) (x : Fin n → Bool) (j : Fin C.length)
    (l : List ℕ) (hc : C[j] = ACGate.andGate l)
    (hk0 : l.getD 0 0 < C.length) (hk1 : l.getD 1 0 < C.length)
    (N : ℕ) (V : Option (Fin C.length) → K) :
    valueIteration (ptMDP (K := K) C x) 1 (N + 1) V (some j) =
      (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N V
          (some ⟨l.getD 0 0, hk0⟩) +
        (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N V
          (some ⟨l.getD 1 0, hk1⟩) := by
  have hq : ∀ a : Bool, qValue (ptMDP (K := K) C x) 1
      (valueIteration (ptMDP (K := K) C x) 1 N V) (some j) a =
      (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N V
          (some ⟨l.getD 0 0, hk0⟩) +
        (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N V
          (some ⟨l.getD 1 0, hk1⟩) := by
    intro a
    have hr : (ptMDP (K := K) C x).reward (some j) a = 0 := by
      simp only [ptMDP, hc]
    have hp : ∀ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob (some j) a s' =
          (1 / 2 : K) * atIdx (l.getD 0 0) s' +
            (1 / 2 : K) * atIdx (l.getD 1 0) s' := by
      intro s'
      simp only [ptMDP, hc]
    simp only [qValue]
    rw [hr]
    have hsum : ∑ s' : Option (Fin C.length),
        (ptMDP (K := K) C x).prob (some j) a s' *
          valueIteration (ptMDP (K := K) C x) 1 N V s' =
        (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N V
            (some ⟨l.getD 0 0, hk0⟩) +
          (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N V
            (some ⟨l.getD 1 0, hk1⟩) := by
      simp only [hp]
      simp only [add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      · have h0 := pt87_b1_atIdxSum
          (valueIteration (ptMDP (K := K) C x) 1 N V)
          (l.getD 0 0) hk0
        simp only [mul_assoc]
        rw [← Finset.mul_sum, h0]
      · have h1 := pt87_b1_atIdxSum
          (valueIteration (ptMDP (K := K) C x) 1 N V)
          (l.getD 1 0) hk1
        simp only [mul_assoc]
        rw [← Finset.mul_sum, h1]
    rw [hsum, zero_add, one_mul]
  rw [pt87_b1_viSucc]
  simp only [bellman]
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    simp [hq a]
  · have hle : qValue (ptMDP (K := K) C x) 1
        (valueIteration (ptMDP (K := K) C x) 1 N V) (some j)
        false ≤
        Finset.univ.sup' Finset.univ_nonempty
          (qValue (ptMDP (K := K) C x) 1
            (valueIteration (ptMDP (K := K) C x) 1 N V)
            (some j)) := by
      apply Finset.le_sup'
      exact Finset.mem_univ false
    rw [hq false] at hle
    exact hle

private theorem pt87_case_bridge {n : ℕ} (C : List (ACGate n)) (x : Fin n → Bool)
    (hwf : WellFormedCircuit C) (m : ℕ) (hm : m < C.length) :
    (circuitEval C x).getD m false = gateValue (circuitEval C x) x (C[m]'hm) := by
  have hlen : (circuitEval C x).length = C.length := pt87_b1_evalLen C x
  have hmem : m < (circuitEval C x).length := by
    rw [hlen]
    exact hm
  have hget : (circuitEval C x).getD m false = (circuitEval C x)[m]'hmem := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmem,
      Option.getD_some]
  have hmain : (circuitEval C x)[m]'hmem =
      gateValue (circuitEval (C.take m) x) x (C[m]'hm) :=
    pt87_b1c1_evalGet C x m hm
  rw [hget, hmain]
  have hpref : ∀ a : ℕ, a < m →
      (circuitEval (C.take m) x).getD a false =
        (circuitEval C x).getD a false := by
    intro a ham
    have htake := pt87_b1c1_evalTake C x m (by omega : m ≤ C.length)
    rw [htake, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take, ite_eq_left ham]
  have hwfm : ∀ a ∈ gateInputs (C[m]'hm), a < m := hwf m hm
  revert hwfm
  cases hgate : C[m]'hm with
  | var i =>
    intro _
    rfl
  | const b =>
    intro _
    rfl
  | notGate a0 =>
    intro hwfm
    simp only [gateInputs] at hwfm
    simp only [gateValue]
    have ha0 : a0 < m := hwfm a0 (by simp)
    rw [hpref a0 ha0]
  | andGate l =>
    intro hwfm
    simp only [gateInputs] at hwfm
    simp only [gateValue]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h y hy
      have h1 : (circuitEval (C.take m) x).getD y false = true := h y hy
      have heq : (circuitEval (C.take m) x).getD y false =
          (circuitEval C x).getD y false :=
        hpref y (hwfm y hy)
      have h2 : (circuitEval C x).getD y false = true := by
        rw [← heq]
        exact h1
      exact h2
    · intro h y hy
      have h1 : (circuitEval C x).getD y false = true := h y hy
      have heq : (circuitEval (C.take m) x).getD y false =
          (circuitEval C x).getD y false :=
        hpref y (hwfm y hy)
      have h2 : (circuitEval (C.take m) x).getD y false = true := by
        rw [heq]
        exact h1
      exact h2
  | orGate l =>
    intro hwfm
    simp only [gateInputs] at hwfm
    simp only [gateValue]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · intro h
      obtain ⟨y, hymem, hpy⟩ := h
      have h1 : (circuitEval (C.take m) x).getD y false = true := hpy
      have heq : (circuitEval (C.take m) x).getD y false =
          (circuitEval C x).getD y false :=
        hpref y (hwfm y hymem)
      have h2 : (circuitEval C x).getD y false = true := by
        rw [← heq]
        exact h1
      exact ⟨y, hymem, h2⟩
    · intro h
      obtain ⟨y, hymem, hqy⟩ := h
      have h1 : (circuitEval C x).getD y false = true := hqy
      have heq : (circuitEval (C.take m) x).getD y false =
          (circuitEval C x).getD y false :=
        hpref y (hwfm y hymem)
      have h2 : (circuitEval (C.take m) x).getD y false = true := by
        rw [heq]
        exact h1
      exact ⟨y, hymem, h2⟩
  | modGate m0 l =>
    intro hwfm
    simp only [gateInputs] at hwfm
    simp only [gateValue]
    have hfil : List.filter (fun a => (circuitEval (C.take m) x).getD a false) l
        = List.filter (fun a => (circuitEval C x).getD a false) l :=
      List.filter_congr (fun y hymem => hpref y (hwfm y hymem))
    rw [hfil]

private theorem pt87_case_var {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (C : List (ACGate n)) (x : Fin n → Bool)
    (hwf : WellFormedCircuit C) (j : Fin C.length) (i : Fin n) (hc : C[j] = ACGate.var i)
    (N : ℕ) :
    ((circuitEval C x).getD j.val false = true →
        valueIteration (ptMDP (K := K) C x) 1 (N + 1) (fun _ => 0) (some j) = 0) ∧
      ((circuitEval C x).getD j.val false = false →
        valueIteration (ptMDP (K := K) C x) 1 (N + 1) (fun _ => 0) (some j) < 0) := by
  have hc' : C[j.val]'j.isLt = ACGate.var i := hc
  have hentry : (circuitEval C x).getD j.val false = x i := by
    have h := pt87_case_bridge C x hwf j.val j.isLt
    rw [hc'] at h
    simp only [gateValue] at h
    exact h
  have hstep := pt87_b1c2_varStep (K := K) C x j i hc N (fun _ => 0)
  rw [pt87_b1_sink C x N] at hstep
  cases hxi : x i with
  | true =>
    constructor
    · intro _
      simp [hstep, hxi]
    · intro hfalse
      rw [hentry, hxi] at hfalse
      simp at hfalse
  | false =>
    constructor
    · intro htrue
      rw [hentry, hxi] at htrue
      simp at htrue
    · intro _
      simp [hstep, hxi]

private theorem pt87_case_and {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (C : List (ACGate n)) (x : Fin n → Bool)
    (hwf : WellFormedCircuit C) (j : Fin C.length) (r0 r1 : ℕ)
    (hc : C[j] = ACGate.andGate [r0, r1]) (h0 : r0 < j.val) (h1 : r1 < j.val) (N : ℕ)
    (ih0 : ((circuitEval C x).getD r0 false = true →
        valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) = 0) ∧
      ((circuitEval C x).getD r0 false = false →
        valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) < 0))
    (ih1 : ((circuitEval C x).getD r1 false = true →
        valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) = 0) ∧
      ((circuitEval C x).getD r1 false = false →
        valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) < 0)) :
    ((circuitEval C x).getD j.val false = true →
        valueIteration (ptMDP (K := K) C x) 1 (N + 1) (fun _ => 0) (some j) = 0) ∧
      ((circuitEval C x).getD j.val false = false →
        valueIteration (ptMDP (K := K) C x) 1 (N + 1) (fun _ => 0) (some j) < 0) := by
  have hc' : C[j.val]'j.isLt = ACGate.andGate [r0, r1] := hc
  have hbridge := pt87_case_bridge C x hwf j.val j.isLt
  rw [hc'] at hbridge
  simp only [List.getD_eq_getElem?_getD, gateValue, List.all_cons,
    List.all_nil, Bool.and_true] at hbridge
  simp only [← List.getD_eq_getElem?_getD] at hbridge
  have hk0 : [r0, r1].getD 0 0 < C.length := Nat.lt_trans h0 j.isLt
  have hk1 : [r0, r1].getD 1 0 < C.length := Nat.lt_trans h1 j.isLt
  have hstep :=
    pt87_b1c2_andStep (K := K) C x j [r0, r1] hc hk0 hk1 N (fun _ => 0)
  change valueIteration (ptMDP (K := K) C x) 1 (N + 1) (fun _ => 0)
      (some j) = (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N
        (fun _ => 0) (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) +
        (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) at hstep
  have hn0 : valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
      (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) ≤ 0 :=
    valueIteration_ptMDP_nonpos C x N _
  have hn1 : valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
      (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) ≤ 0 :=
    valueIteration_ptMDP_nonpos C x N _
  constructor
  · intro hj
    rw [hbridge] at hj
    rw [Bool.and_eq_true] at hj
    obtain ⟨hr0, hr1⟩ := hj
    rw [hstep, ih0.1 hr0, ih1.1 hr1]
    simp
  · intro hj
    rw [hbridge] at hj
    rw [Bool.and_eq_false_iff] at hj
    have hhalf : (0 : K) < 1 / 2 := by positivity
    rw [hstep]
    cases hj with
    | inl hr0 =>
      have e0 : (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N
          (fun _ => 0) (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) < 0 :=
        mul_neg_of_pos_of_neg hhalf (ih0.2 hr0)
      have e1 : (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N
          (fun _ => 0) (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hhalf) hn1
      exact add_neg_of_neg_of_nonpos e0 e1
    | inr hr1 =>
      have e0 : (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N
          (fun _ => 0) (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hhalf) hn0
      have e1 : (1 / 2 : K) * valueIteration (ptMDP (K := K) C x) 1 N
          (fun _ => 0) (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) < 0 :=
        mul_neg_of_pos_of_neg hhalf (ih1.2 hr1)
      exact add_neg_of_nonpos_of_neg e0 e1

private theorem pt87_case_or {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (C : List (ACGate n)) (x : Fin n → Bool)
    (hwf : WellFormedCircuit C) (j : Fin C.length) (r0 r1 : ℕ)
    (hc : C[j] = ACGate.orGate [r0, r1]) (h0 : r0 < j.val) (h1 : r1 < j.val) (N : ℕ)
    (ih0 : ((circuitEval C x).getD r0 false = true →
        valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) = 0) ∧
      ((circuitEval C x).getD r0 false = false →
        valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) < 0))
    (ih1 : ((circuitEval C x).getD r1 false = true →
        valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) = 0) ∧
      ((circuitEval C x).getD r1 false = false →
        valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) < 0)) :
    ((circuitEval C x).getD j.val false = true →
        valueIteration (ptMDP (K := K) C x) 1 (N + 1) (fun _ => 0) (some j) = 0) ∧
      ((circuitEval C x).getD j.val false = false →
        valueIteration (ptMDP (K := K) C x) 1 (N + 1) (fun _ => 0) (some j) < 0) := by
  have hc' : C[j.val]'j.isLt = ACGate.orGate [r0, r1] := hc
  have hbridge := pt87_case_bridge C x hwf j.val j.isLt
  rw [hc'] at hbridge
  simp only [List.getD_eq_getElem?_getD, gateValue, List.any_cons,
    List.any_nil, Bool.or_false] at hbridge
  simp only [← List.getD_eq_getElem?_getD] at hbridge
  have hk0 : [r0, r1].getD 0 0 < C.length := Nat.lt_trans h0 j.isLt
  have hk1 : [r0, r1].getD 1 0 < C.length := Nat.lt_trans h1 j.isLt
  have hstep :=
    pt87_b1c2_orStep (K := K) C x j [r0, r1] hc hk0 hk1 N (fun _ => 0)
  change valueIteration (ptMDP (K := K) C x) 1 (N + 1) (fun _ => 0)
      (some j) = max (valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
        (some ⟨r0, Nat.lt_trans h0 j.isLt⟩)) (valueIteration
        (ptMDP (K := K) C x) 1 N (fun _ => 0)
          (some ⟨r1, Nat.lt_trans h1 j.isLt⟩)) at hstep
  have hn0 : valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
      (some ⟨r0, Nat.lt_trans h0 j.isLt⟩) ≤ 0 :=
    valueIteration_ptMDP_nonpos C x N _
  have hn1 : valueIteration (ptMDP (K := K) C x) 1 N (fun _ => 0)
      (some ⟨r1, Nat.lt_trans h1 j.isLt⟩) ≤ 0 :=
    valueIteration_ptMDP_nonpos C x N _
  constructor
  · intro hj
    rw [hbridge] at hj
    rw [Bool.or_eq_true_iff] at hj
    cases hj with
    | inl hr0 =>
      rw [hstep, ih0.1 hr0]
      exact max_eq_left hn1
    | inr hr1 =>
      rw [hstep, ih1.1 hr1]
      exact max_eq_right hn0
  · intro hj
    rw [hbridge] at hj
    rw [Bool.or_eq_false_iff] at hj
    obtain ⟨hr0, hr1⟩ := hj
    rw [hstep]
    exact max_lt (ih0.2 hr0) (ih1.2 hr1)

private theorem pt87_main_induction {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (C : List (ACGate n)) (x : Fin n → Bool)
    (hwf : WellFormedCircuit C) (hmono : IsMonotoneCircuit C) (h2 : IsFanInTwo C)
    (j : Fin C.length) (k : ℕ) (hk : j.val < k) :
    ((circuitEval C x).getD j.val false = true →
        valueIteration (ptMDP (K := K) C x) 1 k (fun _ => 0) (some j) = 0) ∧
      ((circuitEval C x).getD j.val false = false →
        valueIteration (ptMDP (K := K) C x) 1 k (fun _ => 0) (some j) < 0) := by
  obtain ⟨m, hm⟩ := j
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    cases k with
    | zero =>
      exact absurd hk (Nat.not_lt_zero _)
    | succ N =>
      have hk' : m < N + 1 := hk
      have hmN : m ≤ N := by omega
      have hmem : C[m]'hm ∈ C := List.getElem_mem hm
      cases hc : C[m]'hm with
      | var i =>
        exact pt87_case_var (K := K) C x hwf ⟨m, hm⟩ i hc N
      | const b =>
        have h := hmono _ hmem
        rw [hc] at h
        exact False.elim h
      | notGate a =>
        have h := hmono _ hmem
        rw [hc] at h
        exact False.elim h
      | andGate l =>
        have hlen : l.length = 2 := by
          have h := h2 _ hmem
          simp only [hc] at h
          exact h
        obtain ⟨r0, r1, rfl⟩ := pt87_b1_lenTwo l hlen
        have hm0 : r0 ∈ gateInputs (C[m]'hm) := by
          simp [hc, gateInputs]
        have hm1 : r1 ∈ gateInputs (C[m]'hm) := by
          simp [hc, gateInputs]
        have h0 : r0 < m := hwf m hm r0 hm0
        have h1 : r1 < m := hwf m hm r1 hm1
        have hr0N : r0 < N := Nat.lt_of_lt_of_le h0 hmN
        have hr1N : r1 < N := Nat.lt_of_lt_of_le h1 hmN
        have hlen0 : r0 < C.length := Nat.lt_trans h0 hm
        have hlen1 : r1 < C.length := Nat.lt_trans h1 hm
        have ih0 := ih r0 h0 N hlen0 hr0N
        have ih1 := ih r1 h1 N hlen1 hr1N
        exact pt87_case_and (K := K) C x hwf ⟨m, hm⟩ r0 r1 hc h0 h1 N ih0 ih1
      | orGate l =>
        have hlen : l.length = 2 := by
          have h := h2 _ hmem
          simp only [hc] at h
          exact h
        obtain ⟨r0, r1, rfl⟩ := pt87_b1_lenTwo l hlen
        have hm0 : r0 ∈ gateInputs (C[m]'hm) := by
          simp [hc, gateInputs]
        have hm1 : r1 ∈ gateInputs (C[m]'hm) := by
          simp [hc, gateInputs]
        have h0 : r0 < m := hwf m hm r0 hm0
        have h1 : r1 < m := hwf m hm r1 hm1
        have hr0N : r0 < N := Nat.lt_of_lt_of_le h0 hmN
        have hr1N : r1 < N := Nat.lt_of_lt_of_le h1 hmN
        have hlen0 : r0 < C.length := Nat.lt_trans h0 hm
        have hlen1 : r1 < C.length := Nat.lt_trans h1 hm
        have ih0 := ih r0 h0 N hlen0 hr0N
        have ih1 := ih r1 h1 N hlen1 hr1N
        exact pt87_case_or (K := K) C x hwf ⟨m, hm⟩ r0 r1 hc h0 h1 N ih0 ih1
      | modGate p l =>
        have h := hmono _ hmem
        rw [hc] at h
        exact False.elim h

/-- **PT87 Theorem 1, finite horizon** (p. 445): for a well-formed monotone circuit whose and/or
gates have exactly two references and every horizon `T ≥ |C|`, the optimal undiscounted `T`-stage
value of `ptMDP C x` from the last gate is `≥ 0` (optimal expected cost `≤ 0`) iff the circuit is
true. -/
theorem pt87_finiteHorizon_iff (hwf : WellFormedCircuit C) (hmono : IsMonotoneCircuit C)
    (h2 : IsFanInTwo C) (hne : C ≠ []) (T : ℕ) (hT : C.length ≤ T) :
    0 ≤ valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0) (ptStart C hne) ↔
      (circuitEval C x).getLast? = some true := by
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hne
  have hlt : C.length - 1 < T := by omega
  have hlen : (circuitEval C x).length = C.length := pt87_b1_evalLen C x
  have hmem : C.length - 1 < (circuitEval C x).length := by
    rw [hlen]
    omega
  have hmain := pt87_main_induction (K := K) C x hwf hmono h2
    ⟨C.length - 1, by omega⟩ T hlt
  have hstart : ptStart C hne = some (⟨C.length - 1, by omega⟩ : Fin C.length) := rfl
  rw [hstart, List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem hmem]
  have hgd : (circuitEval C x).getD (C.length - 1) false =
      ((circuitEval C x)[C.length - 1]?.getD false) :=
    List.getD_eq_getElem?_getD
  rw [List.getElem?_eq_getElem hmem, Option.getD_some] at hgd
  cases hb : (circuitEval C x).getD (C.length - 1) false with
  | true =>
    rw [hb] at hgd
    constructor
    · intro _
      rw [← hgd]
    · intro _
      exact le_of_eq (hmain.1 hb).symm
  | false =>
    rw [hb] at hgd
    constructor
    · intro hle
      exact absurd hle (not_le.mpr (hmain.2 hb))
    · intro hcon
      rw [← hgd] at hcon
      simp at hcon

/-- **PT87 Theorem 1 for Markov policies**: under the hypotheses of `pt87_finiteHorizon_iff`, some
Markov policy has undiscounted `T`-stage value `≥ 0` from the last gate (expected cost `≤ 0`) iff
the circuit is true. -/
theorem pt87_finiteHorizon_policy_iff (hwf : WellFormedCircuit C) (hmono : IsMonotoneCircuit C)
    (h2 : IsFanInTwo C) (hne : C ≠ []) (T : ℕ) (hT : C.length ≤ T) :
    (∃ π : ℕ → Option (Fin C.length) → Bool,
        0 ≤ nStageValue (ptMDP (K := K) C x) 1 π T (fun _ => 0) (ptStart C hne)) ↔
      (circuitEval C x).getLast? = some true := by
  have hStoch : (ptMDP (K := K) C x).Stochastic :=
    ptMDP_stochastic C x hwf h2
  have hS3 := pt87_finiteHorizon_iff (K := K) C x hwf hmono h2 hne T hT
  have hG := isGreatest_nStageValue (M := ptMDP (K := K) C x) (γ := 1)
    hStoch zero_le_one T (fun _ => 0)
  have hVI : valueIteration (ptMDP (K := K) C x) 1 T (fun _ => 0)
      = (bellman (ptMDP (K := K) C x) 1)^[T] (fun _ => 0) := rfl
  constructor
  · rintro ⟨π, hπ⟩
    apply hS3.mp
    rw [hVI]
    have hle : nStageValue (ptMDP (K := K) C x) 1 π T (fun _ => 0)
        ≤ (bellman (ptMDP (K := K) C x) 1)^[T] (fun _ => 0) :=
      hG.2 (Set.mem_range_self π)
    exact le_trans hπ (hle (ptStart C hne))
  · intro htrue
    obtain ⟨π₀, hπ₀⟩ := hG.1
    have hEq : nStageValue (ptMDP (K := K) C x) 1 π₀ T (fun _ => 0)
        = (bellman (ptMDP (K := K) C x) 1)^[T] (fun _ => 0) := hπ₀
    refine ⟨π₀, ?_⟩
    have h0 := hS3.mpr htrue
    rw [hVI] at h0
    rw [hEq]
    exact h0

end Cslib.Algorithms.Lean.MarkovDecision.CircuitValue
