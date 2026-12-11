/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.EpistasisPropagation
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

namespace WantedExt.Biology.SerialParallelEpistasisWanted

open Filter Topology
open WantedExt.Biology.EpistasisPropagationWanted

/-- The undirected graph of positive-rate reactions within the two-port module. -/
def moduleGraph {V : Type*} [DecidableEq V] (k : V → V → ℝ)
    (I : Finset V) (a b : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j =>
    i ∈ insert a (insert b I) ∧ j ∈ insert a (insert b I) ∧ 0 < k i j

/-- Parallel reactions have simple I/O paths containing the first but not the second reaction,
and the second but not the first. These paths are necessarily distinct. -/
def IsParallel {V : Type*} (G : SimpleGraph V) (a b : V) (e f : Sym2 V) : Prop :=
  ∃ p q : G.Walk a b, p.IsPath ∧ q.IsPath ∧
    e ∈ p.edges ∧ f ∉ p.edges ∧ f ∈ q.edges ∧ e ∉ q.edges

/-- Serial reactions occur together on a simple I/O path. -/
def IsSerial {V : Type*} (G : SimpleGraph V) (a b : V) (e f : Sym2 V) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ e ∈ p.edges ∧ f ∈ p.edges

/-- Strictly parallel reactions are parallel and are not serial. -/
def IsStrictlyParallel {V : Type*} (G : SimpleGraph V) (a b : V)
    (e f : Sym2 V) : Prop :=
  IsParallel G a b e f ∧ ¬ IsSerial G a b e f

/-- Strictly serial reactions are serial and are not parallel. -/
def IsStrictlySerial {V : Type*} (G : SimpleGraph V) (a b : V)
    (e f : Sym2 V) : Prop :=
  IsSerial G a b e f ∧ ¬ IsParallel G a b e f

/-- Scale both directions of each focal reversible reaction by its relative mutation factor. -/
noncomputable def mutateRates {V : Type*} [DecidableEq V] (k : V → V → ℝ)
    (e f : Sym2 V) (d : ℝ × ℝ) : V → V → ℝ :=
  fun i j => k i j * (if s(i, j) = e then 1 + d.1 else 1) *
    (if s(i, j) = f then 1 + d.2 else 1)

/-- The module's effective forward rate after the two independent reaction mutations. -/
noncomputable def twoReactionRate {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (I : Finset V) (a b : V) (e f : Sym2 V)
    (d : ℝ × ℝ) : ℝ :=
  reducedRate (mutateRates k e f d) I a b

/-- **Serial and parallel reactions fix the sign of metabolic epistasis.** In a finite network
of first-order reversible reactions, positive equilibrium concentrations `w` satisfy Haldane's
relations `k i j * w i = k j i * w j`. A reaction is one unordered pair of metabolites, with
forward and reverse rates stored in `k`; absent reactions have rate zero. The module has two
distinct ports, no other internal/exterior connections, and every internal metabolite lies on
a simple path between the ports within the module, as in the source's Definition 1.

The focal reactions are distinct positive-rate edges. Mutations multiply both directions of
the first by `1 + d.1` and of the second by `1 + d.2`, preserving equilibrium ratios. The
wild-type internal matrix is nonsingular and its effective forward rate is positive. Nonzero
first derivatives of the effective rate with respect to both relative mutations specify the
nondegenerate domain of the normalized small-effect coefficient.

Write `F d` for the mutated effective rate, `Δ d = (F d - F (0,0)) / F (0,0)` for its relative
effect, and `E d = epistasis (Δ (d.1,0)) (Δ (0,d.2)) (Δ d)`. Along the simultaneous limit
`d → (0,0)` with both coordinates nonzero, the neighborhood filter is nontrivial; eventually
the mutation factors are positive, elimination is nonsingular and the effective rates are
positive for all three mutated genotypes, and both individual relative effects are nonzero.
There is a finite limit `ε` of `E`. Strictly parallel reactions imply `ε ≤ 0`, and strictly
serial reactions imply `1 ≤ ε`. No bound is asserted for serial–parallel reactions.

Source: S. Kryazhimskiy, "Emergence and propagation of epistasis in metabolic networks",
eLife 10 (2021), e60200, Definition 1, the definitions of parallel and serial reactions,
Equation (5), and Theorem 2. https://doi.org/10.7554/eLife.60200 -/
public theorem_wanted serial_parallel_epistasis
    {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (w : V → ℝ) (I : Finset V) (a b : V) (e f : Sym2 V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0)
    (hw : ∀ i, 0 < w i) (hbalance : ∀ i j, k i j * w i = k j i * w j)
    (hmodule : IsTwoPortModule k I a b)
    (hpaths : ∀ i ∈ I, ∃ p : (moduleGraph k I a b).Walk a b,
      p.IsPath ∧ i ∈ p.support)
    (he : e ∈ (moduleGraph k I a b).edgeSet)
    (hf : f ∈ (moduleGraph k I a b).edgeSet) (hne : e ≠ f)
    (hI : (internalMatrix k I).det ≠ 0) (hy : 0 < reducedRate k I a b)
    (hA : deriv (fun t => twoReactionRate k I a b e f (t, 0)) 0 ≠ 0)
    (hB : deriv (fun t => twoReactionRate k I a b e f (0, t)) 0 ≠ 0) :
    let F := twoReactionRate k I a b e f
    let Δ := fun d => (F d - F (0, 0)) / F (0, 0)
    let E := fun d : ℝ × ℝ => epistasis (Δ (d.1, 0)) (Δ (0, d.2)) (Δ d)
    let L := 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)
    L.NeBot ∧
    (∀ᶠ d in L, -1 < d.1 ∧ -1 < d.2 ∧
      (∀ t : ℝ × ℝ, t = d ∨ t = (d.1, 0) ∨ t = (0, d.2) →
        (internalMatrix (mutateRates k e f t) I).det ≠ 0 ∧ 0 < F t) ∧
      Δ (d.1, 0) ≠ 0 ∧ Δ (0, d.2) ≠ 0) ∧
    ∃ ε : ℝ, Tendsto E L (𝓝 ε) ∧
      (IsStrictlyParallel (moduleGraph k I a b) a b e f → ε ≤ 0) ∧
      (IsStrictlySerial (moduleGraph k I a b) a b e f → 1 ≤ ε)

end WantedExt.Biology.SerialParallelEpistasisWanted
