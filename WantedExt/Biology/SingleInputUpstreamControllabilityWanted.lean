/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix
public import MathlibExt.Analysis.Control.SingleInputStructuralControllability

/-!
# Single-input structural controllability through a minimal upstream set

The network of arbitrary-order rational nodal systems is structurally controllable
with one input attached to a minimum upstream (power dominating) set, and upstream
attachment is necessary. Positive dynamic order at each node rules out stateless
transfer functions.
-/

@[expose] public section

namespace WantedExt.Biology.SingleInputUpstreamControllabilityWanted

open MathlibExt.Analysis.Control
open BigOperators

/-- Total number of network states: node `i` carries `ddeg i` states of a minimal
realization of its transfer function. -/
def totalStates {N : ℕ} (ddeg : Fin N → ℕ) : ℕ :=
  ∑ i, ddeg i

/-- Canonical enumeration of the network states as `Fin (totalStates ddeg)`: the states
of node `i` are indexed by `Fin (ddeg i)`. -/
noncomputable def stateEquiv {N : ℕ} (ddeg : Fin N → ℕ) :
    (Σ i : Fin N, Fin (ddeg i)) ≃ Fin (totalStates ddeg) :=
  (Fintype.equivFin (Σ i : Fin N, Fin (ddeg i))).trans
    (finCongr (by simp [totalStates, Fintype.card_sigma, Fintype.card_fin]))

/-- Feedthrough gain of node `i`: the leading numerator coefficient when the transfer
function is proper but not strictly proper (`ndeg i = ddeg i`), and `0` otherwise. -/
def nodalFeedthrough {N : ℕ} (ddeg ndeg : Fin N → ℕ)
    (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ) (i : Fin N) : ℝ :=
  if _ : ndeg i = ddeg i then num i (Fin.last (ndeg i)) else 0

/-- Output row of node `i` in controller canonical form: the numerator coefficients
padded with zeros above `ndeg i`, minus the feedthrough times the denominator
coefficients. -/
def nodalOutputRow {N : ℕ} {ddeg ndeg : Fin N → ℕ}
    (den : (i : Fin N) → Fin (ddeg i) → ℝ)
    (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ)
    (i : Fin N) : Matrix (Fin 1) (Fin (ddeg i)) ℝ :=
  Matrix.of fun _ a =>
    (if h : (a : ℕ) ≤ ndeg i then num i ⟨a, Nat.lt_succ_of_le h⟩ else 0) -
      nodalFeedthrough ddeg ndeg num i * den i a

/-- State matrix of node `i` in controller canonical form: ones on the superdiagonal
and negated denominator coefficients in the last row. -/
def nodalStateMatrix {N : ℕ} {ddeg : Fin N → ℕ}
    (den : (i : Fin N) → Fin (ddeg i) → ℝ)
    (i : Fin N) : Matrix (Fin (ddeg i)) (Fin (ddeg i)) ℝ :=
  Matrix.of fun a b =>
    if (b : ℕ) = (a : ℕ) + 1 then 1
    else if (a : ℕ) = ddeg i - 1 then -(den i b) else 0

/-- Input matrix of node `i` in controller canonical form: the last basis vector. -/
def nodalInputMatrix {N : ℕ} {ddeg : Fin N → ℕ} (i : Fin N) :
    Matrix (Fin (ddeg i)) (Fin 1) ℝ :=
  Matrix.of fun a _ => if (a : ℕ) = ddeg i - 1 then 1 else 0

/-- Network state matrix on the sigma state index: block-diagonal nodal dynamics plus
the interconnection, which feeds node outputs through the coupling weights `Atilde`
(resolved by `W`) into the node input vectors. -/
def networkStateMatrix {N : ℕ} (ddeg ndeg : Fin N → ℕ)
    (den : (i : Fin N) → Fin (ddeg i) → ℝ)
    (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ)
    (Atilde W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Σ i : Fin N, Fin (ddeg i)) (Σ i : Fin N, Fin (ddeg i)) ℝ :=
  Matrix.of fun s t =>
    (if h : s.1 = t.1 then
      nodalStateMatrix den s.1 s.2 (cast (congrArg (fun j => Fin (ddeg j)) h.symm) t.2)
      else 0) +
      nodalInputMatrix s.1 s.2 0 *
        ∑ l, W s.1 l * Atilde l t.1 * nodalOutputRow den num t.1 0 t.2

/-- Network input matrix on the sigma state index: the external inputs enter through
`B` (resolved by `W`) into each node's input vector. -/
def networkInputMatrix {N P : ℕ} (ddeg : Fin N → ℕ)
    (B : Matrix (Fin N) (Fin P) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Σ i : Fin N, Fin (ddeg i)) (Fin P) ℝ :=
  Matrix.of fun s j =>
    nodalInputMatrix s.1 s.2 0 * ∑ l, W s.1 l * B l j

/-- The network of arbitrary-order rational nodal systems admits a controllable
parameter realization with node-level input matrix `B`. The free parameters are the
denominator coefficients `den` (monic normalization, so `ddeg i` free coefficients),
the numerator coefficients `num` (`ndeg i + 1` free coefficients), and the coupling
weights `Atilde` preserving the structural zeros of `A`; all polynomial coefficients
are nonzero. `W` right-inverts `1 - Atilde * diag γ` to resolve the feedthrough loop.
Each nodal realization is minimal (controllable and observable Kalman tests), and the
network Kalman matrix has full rank `totalStates ddeg`. -/
noncomputable def HasNodalControllableRealization {N P : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (ddeg ndeg : Fin N → ℕ)
    (B : Matrix (Fin N) (Fin P) ℝ) : Prop :=
  ∃ (den : (i : Fin N) → Fin (ddeg i) → ℝ)
    (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ)
    (Atilde W : Matrix (Fin N) (Fin N) ℝ),
    (∀ i a, den i a ≠ 0) ∧
    (∀ i c, num i c ≠ 0) ∧
    (∀ i k, A i k = 0 → Atilde i k = 0) ∧
    (1 - Atilde * Matrix.diagonal (nodalFeedthrough ddeg ndeg num)) * W = 1 ∧
    (∀ i, (reachabilityMatrix (nodalStateMatrix den i)
      (nodalInputMatrix i) (ddeg i)).rank = ddeg i) ∧
    (∀ i, (reachabilityMatrix (nodalStateMatrix den i).transpose
      (nodalOutputRow den num i).transpose (ddeg i)).rank = ddeg i) ∧
    (reachabilityMatrix
      ((networkStateMatrix ddeg ndeg den num Atilde W).submatrix
        (stateEquiv ddeg).symm (stateEquiv ddeg).symm)
      ((networkInputMatrix ddeg B W).submatrix (stateEquiv ddeg).symm id)
      (totalStates ddeg)).rank = totalStates ddeg

/-- A node set `D` is upstream if every node is reachable by a directed path from `D`,
following nonzero entries of `A` (edge `k → i` when `A i k ≠ 0`). Reachability includes
the empty path, so nodes of `D` are downstream of `D`. This is the power dominating set
condition of Cowan et al., Definition 1. -/
def IsUpstreamSet {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (D : Set (Fin N)) : Prop :=
  ∀ j, ∃ d ∈ D, Relation.ReflTransGen (fun k i => A i k ≠ 0) d j

/-- A finite node set `D` is a minimum upstream set if it is upstream and has least
cardinality among upstream sets. This is the power dominating set (PDS) of Cowan et al. -/
def IsMinimumUpstreamSet {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (D : Finset (Fin N)) : Prop :=
  IsUpstreamSet A ↑D ∧ ∀ E : Finset (Fin N), IsUpstreamSet A ↑E → D.card ≤ E.card

/-- **One input at the upstream set** (Cowan et al., Proposition 2). For any finite nonempty
directed network where each node is a single-input single-output system with a proper
rational transfer function of positive dynamic order, a controllable realization exists
with one independent input connected to a minimum upstream set `D`, and one is the least
such number of inputs. Moreover, any controllable input matrix drives an upstream set, so
upstream attachment is necessary.

`ddeg` and `ndeg` record the denominator and numerator degrees (`deg d_i`, `deg n_i`);
`hproper` is properness (`deg n_i ≤ deg d_i`) and `hord` is positive dynamic order
(`deg d_i ≥ 1`), which rules out stateless constant-transfer-function nodes and restores
necessity. Each node carries the `ddeg i` states of a minimal realization of its transfer
function in controller canonical form with free nonzero polynomial coefficients, coupled
through the structural weights of `A` as in `HasNodalControllableRealization`. The
hypothesis `0 < N` makes explicit the nonempty-network condition.

Source: N. J. Cowan, E. J. Chastain, D. A. Vilhena, J. S. Freudenberg, C. T. Bergstrom,
"Nodal dynamics, not degree distributions, determine the structural controllability of complex
networks", PLoS ONE 7(6) (2012), e38398, Definition 1, Proposition 2, Equation (5) and Figure 1,
https://doi.org/10.1371/journal.pone.0038398. -/
theorem_wanted singleInput_upstreamStructuralControllability {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (ddeg ndeg : Fin N → ℕ)
    (hproper : ∀ i, ndeg i ≤ ddeg i)
    (hord : ∀ i, 0 < ddeg i)
    (D : Finset (Fin N))
    (hD : IsMinimumUpstreamSet A D) :
    HasNodalControllableRealization A ddeg ndeg
      (fun i (_ : Fin 1) => if i ∈ D then 1 else 0) ∧
      IsLeast {P : ℕ | ∃ B : Matrix (Fin N) (Fin P) ℝ,
        HasNodalControllableRealization A ddeg ndeg B} 1 ∧
      (∀ (P : ℕ) (B : Matrix (Fin N) (Fin P) ℝ),
        HasNodalControllableRealization A ddeg ndeg B →
          IsUpstreamSet A {i | ∃ j, B i j ≠ 0})

end WantedExt.Biology.SingleInputUpstreamControllabilityWanted
