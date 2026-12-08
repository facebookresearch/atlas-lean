/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.GraphTheory.FordFulkersonTermination

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- Integral nonnegative capacities: every entry is a natural number. -/
def IsIntegralCap {V : Type*} [Fintype V] [DecidableEq V] (cap : V → V → ℝ) : Prop :=
  ∀ u v, ∃ k : ℕ, cap u v = (k : ℝ)

/-- Integral flow: every entry is an integer. -/
def IsIntegralFlow {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → ℝ) : Prop :=
  ∀ u v, ∃ k : ℤ, f u v = (k : ℝ)

/-- Residual step from `u` to `w` for capacities `cap` and flow `f`: `f u w < cap u w` (forward
residual capacity) or `0 < f w u` (backward flow). -/
def IsResidualStep {V : Type*} (cap f : V → V → ℝ) (u w : V) : Prop :=
  f u w < cap u w ∨ 0 < f w u

/-- Residual `s`-`t` walk of length `n`: a vertex sequence `vv` with `vv 0 = s` and `vv n = t` such
that for each `i < n` there is a residual step from `vv i` to `vv (i + 1)`, that is,
`f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))` or `0 < f (vv (i + 1)) (vv i)`. Vertices may
repeat. -/
def IsResidualPath {V : Type*} (cap : V → V → ℝ) (s t : V) (f : V → V → ℝ)
    (n : ℕ) (vv : ℕ → V) : Prop :=
  vv 0 = s ∧ (∀ i, i < n → IsResidualStep cap f (vv i) (vv (i + 1))) ∧ vv n = t

/-- Directed residual `s`-`t` path: a vertex sequence `vv` of positive length `n` with `vv 0 = s`
and `vv n = t`, and a recorded forward/backward choice `dir` at each step `i < n`. `dir i = true`
selects the forward arc `(vv i, vv (i + 1))` with spare capacity,
`f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))`; `dir i = false` selects the backward arc
`(vv (i + 1), vv i)` carrying flow, `0 < f (vv (i + 1)) (vv i)`. The vertices `vv 0, …, vv n` are
distinct. -/
def IsDirectedResidualPath {V : Type*} (cap : V → V → ℝ) (s t : V) (f : V → V → ℝ)
    (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) : Prop :=
  vv 0 = s ∧ vv n = t ∧ 0 < n ∧
    (∀ i, i < n →
      ((dir i = true ∧ f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))) ∨
       (dir i = false ∧ 0 < f (vv (i + 1)) (vv i)))) ∧
    (∀ i j, i ≤ n → j ≤ n → vv i = vv j → i = j)

/-- Gap along `(vv, dir)` at index `i`: `cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))` (forward
residual capacity) if `dir i = true`, and `f (vv (i + 1)) (vv i)` (backward flow) if
`dir i = false`. -/
noncomputable def gap {V : Type*} (cap f : V → V → ℝ) (vv : ℕ → V)
    (dir : ℕ → Bool) (i : ℕ) : ℝ :=
  if dir i then cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))
  else f (vv (i + 1)) (vv i)

/-- Bottleneck value: the positive minimum of the gaps along a directed path. -/
def IsBottleneck {V : Type*} (cap f : V → V → ℝ) (n : ℕ) (vv : ℕ → V)
    (dir : ℕ → Bool) (δ : ℝ) : Prop :=
  0 < δ ∧ 0 < n ∧ (∀ i, i < n → δ ≤ gap cap f vv dir i) ∧
    (∃ i, i < n ∧ δ = gap cap f vv dir i)

/-- Augment `f` along `(vv, dir)` of length `n` by `δ`: the value at `(a, b)` is `f a b` plus `δ`
for each index `i < n` with `dir i = true`, `vv i = a` and `vv (i + 1) = b`, minus `δ` for each
index `i < n` with `dir i = false`, `vv i = b` and `vv (i + 1) = a`. So `δ` is added on each forward
arc and subtracted on each backward arc of the path, counted with multiplicity. -/
noncomputable def augment {V : Type*} [DecidableEq V]
    (f : V → V → ℝ) (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) (δ : ℝ) : V → V → ℝ :=
  fun a b =>
    f a b
      + ∑ i ∈ Finset.range n,
        (if dir i = true ∧ vv i = a ∧ vv (i + 1) = b then δ else 0)
      - ∑ i ∈ Finset.range n,
        (if dir i = false ∧ vv i = b ∧ vv (i + 1) = a then δ else 0)

/-- One Ford–Fulkerson step: bottleneck augmentation along some simple directed
residual `s`-`t` path. -/
def IsFFStep {V : Type*} [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (f f' : V → V → ℝ) : Prop :=
  ∃ n vv dir δ, IsDirectedResidualPath cap s t f n vv dir ∧
    IsBottleneck cap f n vv dir δ ∧ f' = augment f n vv dir δ

/-- Ford–Fulkerson run from the zero flow: augment while a residual walk exists,
else stay. -/
def IsFFRun {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (fs : ℕ → V → V → ℝ) : Prop :=
  fs 0 = 0 ∧
    ∀ i, ((¬∃ n vv, IsResidualPath cap s t (fs i) n vv) ∧ fs (i + 1) = fs i) ∨
      IsFFStep cap s t (fs i) (fs (i + 1))

/-- Ford–Fulkerson terminates on integral capacities: let `V` be a finite vertex type with at least
two vertices, `s ≠ t`, and `cap : V → V → ℝ` a capacity function whose values are natural numbers.
There is a natural number `Fstar` such that every Ford–Fulkerson run `fs` from the zero flow
(`IsFFRun`: augment by the bottleneck along some simple directed residual `s`-`t` path while a
residual `s`-`t` walk exists, else stay) reaches, at some index `k ≤ Fstar`, a feasible integral
flow `fs k` of value `Fstar` whose value is at least that of every feasible flow, with no residual
`s`-`t` walk, and with `fs j = fs k` for every `j ≥ k`. Capacities and flows are functions on all
ordered pairs of vertices, as in `IsFeasibleFlow` and `flowValue`. Source: L. R. Ford Jr. and D. R.
Fulkerson, *Flows in Networks*, Princeton University Press, 1962, Ch. I, §5–8,
`https://doi.org/10.1515/9781400875184`. -/
public theorem_wanted ford_fulkerson_terminates_integral
    {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V)
    (hcardV : 2 ≤ Fintype.card V)
    (hst : s ≠ t)
    (hcap_nonneg : ∀ u v, 0 ≤ cap u v)
    (hcap_int : IsIntegralCap cap) :
    ∃ Fstar : ℕ,
      ∀ fs : ℕ → V → V → ℝ, IsFFRun cap s t fs →
        ∃ k, k ≤ Fstar ∧
          IsFeasibleFlow cap s t (fs k) ∧
          IsIntegralFlow (fs k) ∧
          flowValue s (fs k) = (Fstar : ℝ) ∧
          (∀ f' : V → V → ℝ, IsFeasibleFlow cap s t f' → flowValue s f' ≤ flowValue s (fs k)) ∧
          (¬∃ n vv, IsResidualPath cap s t (fs k) n vv) ∧
          (∀ j, k ≤ j → fs j = fs k)

end WantedExt.GraphTheory.FordFulkersonTermination
