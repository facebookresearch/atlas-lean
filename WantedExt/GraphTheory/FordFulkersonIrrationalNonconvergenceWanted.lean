/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace MathlibExt.GraphTheory.FordFulkersonIrrationalNonconvergenceWanted

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- An augmenting path for `f`: a simple walk `vv 0, …, vv n` from `s` to `t` whose every
step is residual, i.e. has spare forward capacity or positive backward flow. -/
def IsAugmentingPath {V : Type*} (cap f : V → V → ℝ) (s t : V) (n : ℕ) (vv : ℕ → V) : Prop :=
  vv 0 = s ∧ vv n = t ∧
  (∀ i, i < n →
    f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1)) ∨ 0 < f (vv (i + 1)) (vv i)) ∧
  ∀ i j, i ≤ n → j ≤ n → vv i = vv j → i = j

/-- Residual capacity usable at step `i` of the walk: the spare forward capacity when the
step is forward-residual, otherwise the backward flow available for cancellation. -/
noncomputable def resGap {V : Type*} (cap f : V → V → ℝ) (vv : ℕ → V) (i : ℕ) : ℝ :=
  if f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))
  then cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))
  else f (vv (i + 1)) (vv i)

/-- For each arc `(a,b)`, add `δ` once if one of the first `n` steps goes from `a` to `b` with spare
forward capacity. Otherwise subtract `δ` once if one goes from `b` to `a` with no spare forward
capacity on `(b,a)`. Leave every other arc unchanged. -/
noncomputable def augmentFlow {V : Type*} [DecidableEq V] (vv : ℕ → V) (n : ℕ)
    (cap f : V → V → ℝ) (δ : ℝ) : V → V → ℝ := fun a b =>
  if ∃ i, i < n ∧ vv i = a ∧ vv (i + 1) = b ∧
      f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1)) then f a b + δ
  else if ∃ i, i < n ∧ vv i = b ∧ vv (i + 1) = a ∧
      ¬ f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1)) then f a b - δ
  else f a b

/-- One Ford–Fulkerson augmentation step: `f'` is `f` augmented along some augmenting path
by exactly the bottleneck residual capacity of that path. -/
def IsFFStep {V : Type*} [DecidableEq V] (cap : V → V → ℝ) (s t : V)
    (f f' : V → V → ℝ) : Prop :=
  ∃ (n : ℕ) (vv : ℕ → V) (δ : ℝ),
    IsAugmentingPath cap f s t n vv ∧
    0 < δ ∧
    (∀ i, i < n → δ ≤ resGap cap f vv i) ∧
    (∃ i, i < n ∧ δ = resGap cap f vv i) ∧
    f' = augmentFlow vv n cap f δ

/-- **Augmenting paths need not reach a maximum flow on irrational capacities.** There is a
finite directed network with nonnegative arc capacities, at least one of them irrational, on
which the Ford–Fulkerson method, for a suitable infinite choice of augmenting paths, never
terminates: the run starts from the zero flow (`f 0 = fun _ _ => 0`), every iterate is a
feasible flow, each iterate augments the previous one along an augmenting path by the
bottleneck amount, and the flow values converge to a limit strictly smaller than the value
of every maximum flow. The requirements that `s ≠ t` and that capacities are nonnegative
are the standard hypotheses of the sources.

Sources: L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University
Press, 1962, Ch. I, §5–8, `https://doi.org/10.1515/9781400875184` (10-vertex network);
U. Zwick, "The smallest networks on which the Ford–Fulkerson maximum flow procedure may
fail to terminate", *Theoretical Computer Science* 148(1) (1995), 165–170,
`https://doi.org/10.1016/0304-3975(95)00022-O` (6-vertex, 9-edge networks, one with a
capacity of `(√5 - 1)/2`). -/
public theorem_wanted ford_fulkerson_irrational_nonconvergence :
  ∃ (n : ℕ) (cap : Fin n → Fin n → ℝ) (s t : Fin n),
    s ≠ t ∧
    (∀ u v, 0 ≤ cap u v) ∧
    (∃ u v, Irrational (cap u v)) ∧
    ∃ (f : ℕ → Fin n → Fin n → ℝ) (L : ℝ),
      (f 0 = fun _ _ => 0) ∧
      (∀ k, IsFeasibleFlow cap s t (f k)) ∧
      (∀ k, IsFFStep cap s t (f k) (f (k + 1))) ∧
      Filter.Tendsto (fun k => flowValue s (f k)) Filter.atTop (nhds L) ∧
      ∀ fmax : Fin n → Fin n → ℝ, IsFeasibleFlow cap s t fmax →
        (∀ f' : Fin n → Fin n → ℝ, IsFeasibleFlow cap s t f' →
          flowValue s f' ≤ flowValue s fmax) →
        L < flowValue s fmax

end MathlibExt.GraphTheory.FordFulkersonIrrationalNonconvergenceWanted
