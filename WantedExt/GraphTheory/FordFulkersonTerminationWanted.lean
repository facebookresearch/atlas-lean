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

/-- Residual step from `u` to `w`: forward residual capacity or backward flow. -/
def IsResidualStep {V : Type*} (cap f : V → V → ℝ) (u w : V) : Prop :=
  f u w < cap u w ∨ 0 < f w u

/-- Residual `s`-`t` walk as vertices `vv` of length `n` from `s` to `t`. -/
def IsResidualPath {V : Type*} (cap : V → V → ℝ) (s t : V) (f : V → V → ℝ)
    (n : ℕ) (vv : ℕ → V) : Prop :=
  vv 0 = s ∧ (∀ i, i < n → IsResidualStep cap f (vv i) (vv (i + 1))) ∧ vv n = t

/-- Directed residual `s`-`t` path: simple vertex sequence `vv` of length `n` from `s`
to `t` with a recorded forward/backward choice `dir` at each step. `dir i = true`
selects the forward arc `(vv i, vv (i + 1))` with spare capacity; `dir i = false`
selects the backward arc `(vv (i + 1), vv i)` carrying flow. Vertices are distinct. -/
def IsDirectedResidualPath {V : Type*} (cap : V → V → ℝ) (s t : V) (f : V → V → ℝ)
    (n : ℕ) (vv : ℕ → V) (dir : ℕ → Bool) : Prop :=
  vv 0 = s ∧ vv n = t ∧ 0 < n ∧
    (∀ i, i < n →
      ((dir i = true ∧ f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))) ∨
       (dir i = false ∧ 0 < f (vv (i + 1)) (vv i)))) ∧
    (∀ i j, i ≤ n → j ≤ n → vv i = vv j → i = j)

/-- Gap along a directed path at index `i`: forward residual capacity or backward flow,
according to the recorded choice. -/
noncomputable def gap {V : Type*} (cap f : V → V → ℝ) (vv : ℕ → V)
    (dir : ℕ → Bool) (i : ℕ) : ℝ :=
  if dir i then cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))
  else f (vv (i + 1)) (vv i)

/-- Bottleneck value: the positive minimum of the gaps along a directed path. -/
def IsBottleneck {V : Type*} (cap f : V → V → ℝ) (n : ℕ) (vv : ℕ → V)
    (dir : ℕ → Bool) (δ : ℝ) : Prop :=
  0 < δ ∧ 0 < n ∧ (∀ i, i < n → δ ≤ gap cap f vv dir i) ∧
    (∃ i, i < n ∧ δ = gap cap f vv dir i)

/-- Augment `f` along the directed path `(vv, dir)` of length `n` by `δ`. -/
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

/-- Ford–Fulkerson terminates on integral capacities: from the zero flow, bottleneck
augmentation along any residual `s`-`t` path reaches an integral maximum flow in at most
`Fstar` steps, where `Fstar` is the maximum flow value. Capacities are dense
`V → V → ℝ` reusing `IsFeasibleFlow`/`flowValue`, so the page's `m ≥ 1` has no
counterpart and all-zero capacities (`Fstar = 0`) are allowed. Each augmentation follows
a simple directed residual path: distinct vertices with a recorded forward/backward
choice per step, so every residual-path choice of the method is covered and augmentation
stays feasible. Termination is the absence of any residual `s`-`t` walk, equivalent to
the absence of a simple residual path. Source: L. R. Ford Jr. and D. R. Fulkerson,
*Flows in Networks*, Princeton University Press, 1962, Ch. I, §5–8,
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
