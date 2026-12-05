/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Laplacian dynamics and matrix-tree steady states of regulatory microstates
-/

@[expose] public section

namespace WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted

open Matrix Finset
open scoped BigOperators

/-- The Laplacian `𝓛(G)` of a rate matrix `W`: `𝓛 j i = W i j` for `j ≠ i` and
`𝓛 i i = -∑_{k ≠ i} W i k`. Parallel edges are summed in `W`. -/
noncomputable def laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : Matrix V V ℝ :=
  fun j i => if j = i then -∑ k ∈ Finset.univ.erase i, W i k else W i j

/-- `u` is a trajectory of the master equation `du/dt = 𝓛(G) u`: each coordinate has
derivative given by the Laplacian applied to the current distribution. -/
def IsMasterSolution {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (u : ℝ → V → ℝ) : Prop :=
  ∀ t j, HasDerivAt (fun s => u s j) ((laplacian W *ᵥ (u t)) j) t

/-- `j` is reachable from `i` by a path of positive-rate edges. -/
def Reachable {V : Type*} (W : V → V → ℝ) (i j : V) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < W a b) i j

/-- `G` is strongly connected: every vertex reaches every other vertex. -/
def StronglyConnected {V : Type*} (W : V → V → ℝ) : Prop :=
  ∀ i j, Reachable W i j

/-- Every positive-rate edge has a positive-rate reverse edge. -/
def Reversible {V : Type*} (W : V → V → ℝ) : Prop :=
  ∀ i j, 0 < W i j → 0 < W j i

/-- `t` encodes a spanning tree rooted at `r`: `r` is fixed, every other vertex has a
positive-rate tree edge `i → t i`, and iterating `t` reaches `r` from every vertex. -/
def IsTree {V : Type*} (W : V → V → ℝ) (r : V) (t : V → V) : Prop :=
  t r = r ∧ (∀ i, i ≠ r → 0 < W i (t i)) ∧ ∀ i, ∃ m, t^[m] i = r

/-- The matrix-tree weight `ρ_r = ∑_{T ∈ Θ_r} ∏_{(k → l) ∈ T} W k l`: the sum over
spanning trees rooted at `r` of the products of their edge rates. -/
noncomputable def treeWeight {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (r : V) : ℝ := by
  classical
  exact ∑ t ∈ Finset.univ.filter (IsTree W r),
    ∏ i ∈ Finset.univ.erase r, W i (t i)

/-- A path of `n` positive-rate edges from `r` to `j`, as vertices `v 0, …, v n`. -/
def IsPath {V : Type*} (W : V → V → ℝ) (r j : V) (n : ℕ) (v : Fin (n + 1) → V) : Prop :=
  v 0 = r ∧ v (Fin.last n) = j ∧ ∀ k : Fin n, 0 < W (v k.castSucc) (v k.succ)

/-- The detailed-balance product `∏_{k} W(v_k, v_{k+1}) / W(v_{k+1}, v_k)` along a path. -/
noncomputable def pathWeight {V : Type*} (W : V → V → ℝ) (n : ℕ) (v : Fin (n + 1) → V) : ℝ :=
  ∏ k : Fin n, W (v k.castSucc) (v k.succ) / W (v k.succ) (v k.castSucc)

/-- `rev` pairs each directed edge with its reverse: it swaps endpoints and is an involution. -/
def IsEdgeReversal {V E : Type*} (src tgt : E → V) (rev : E → E) : Prop :=
  (∀ e, src (rev e) = tgt e) ∧ (∀ e, tgt (rev e) = src e) ∧ ∀ e, rev (rev e) = e

/-- The edge rates `rate` sum to `W`: for `i ≠ j`, `W i j` is the sum of `rate e` over
edges `e` from `i` to `j`. -/
def IsSummedRates {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (src tgt : E → V) (rate : E → ℝ) (W : V → V → ℝ) : Prop :=
  ∀ i j, i ≠ j → W i j = ∑ e ∈ Finset.univ.filter (fun e => src e = i ∧ tgt e = j), rate e

/-- An edge-path of `n` edges from `r` to `j`: vertices `v 0, …, v n` with `v 0 = r` and
`v n = j`, each step `k` realized by the edge `e k` from `v k` to `v (k+1)`. -/
def IsEdgePath {V E : Type*} (src tgt : E → V) (r j : V) (n : ℕ)
    (v : Fin (n + 1) → V) (e : Fin n → E) : Prop :=
  v 0 = r ∧ v (Fin.last n) = j ∧
    ∀ k : Fin n, src (e k) = v k.castSucc ∧ tgt (e k) = v k.succ

/-- The detailed-balance product `∏_{k} rate(e_k) / rate(rev e_k)` along an edge-path. -/
noncomputable def edgePathWeight {E : Type*} (rate : E → ℝ) (rev : E → E)
    (n : ℕ) (e : Fin n → E) : ℝ :=
  ∏ k : Fin n, rate (e k) / rate (rev (e k))

/-- `i` and `j` reach each other: they lie in the same strongly connected component. -/
def SameSCC {V : Type*} (W : V → V → ℝ) (i j : V) : Prop :=
  Reachable W i j ∧ Reachable W j i

/-- `C` is a strongly connected component: nonempty, pairwise mutually reachable, maximal. -/
def IsSCC {V : Type*} (W : V → V → ℝ) (C : Set V) : Prop :=
  C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, SameSCC W i j) ∧
    ∀ i ∈ C, ∀ k, SameSCC W i k → k ∈ C

/-- `C` is a terminal strongly connected component: an SCC with no positive-rate edge leaving it. -/
def IsTerminal {V : Type*} (W : V → V → ℝ) (C : Set V) : Prop :=
  IsSCC W C ∧ ∀ i ∈ C, ∀ k, 0 < W i k → k ∈ C

/-- `t` encodes a spanning tree of `C` rooted at `r`: as `IsTree` within `C`, fixing vertices
outside `C`. -/
def IsTreeOn {V : Type*} (W : V → V → ℝ) (C : Set V) (r : V) (t : V → V) : Prop :=
  r ∈ C ∧ t r = r ∧ (∀ i, i ∉ C → t i = i) ∧
    (∀ i, i ∈ C → i ≠ r → 0 < W i (t i) ∧ t i ∈ C) ∧
    ∀ i, i ∈ C → ∃ m, t^[m] i = r

/-- The matrix-tree weight within `C`, summing only trees of the induced subgraph on `C`. -/
noncomputable def treeWeightOn {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (C : Set V) (r : V) : ℝ := by
  classical
  exact ∑ t ∈ Finset.univ.filter (IsTreeOn W C r),
    ∏ i ∈ Finset.univ.filter (fun i => i ∈ C ∧ i ≠ r), W i (t i)

/-- The steady-state basis vector of a terminal component `C`: the within-`C` tree weights on `C`
and `0` elsewhere. -/
noncomputable def terminalBasis {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (C : Set V) : V → ℝ := by
  classical
  exact fun j => if j ∈ C then treeWeightOn W C j else 0

/-- **Laplacian dynamics and matrix-tree steady states of regulatory microstates.**

Microstates are a finite nonempty type `V` (`[Fintype V]`, `[Nonempty V]`) with reference `r`
(the source's microstate `1`); `W i j ≥ 0` with `W i i = 0` is the summed transition rate from
`i` to `j` (an edge exactly when positive). The Laplacian is `laplacian`, steady states are
`laplacian W *ᵥ u = 0`, and `∑ j, 𝓛 j i = 0` is `𝟙ᵀ 𝓛 = 0`. Trajectories `IsMasterSolution`
satisfy `du/dt = 𝓛(G) u` coordinatewise via `HasDerivAt` and conserve total probability between
any two times. When strongly connected, the kernel is spanned by the positive matrix-tree
weights `treeWeight`; the normalized weights are the unique steady-state probabilities. At
equilibrium, individual edges `E` with endpoints `src`, `tgt`, positive rates `rate` and reverse
pairing `rev` (`IsEdgeReversal`, summing to `W` via `IsSummedRates`) are pairwise balanced
(`rho (src e) * rate e = rho (tgt e) * rate (rev e)`); the weights with `ρ r = 1` equal the
reversible edge-path products `edgePathWeight`, hence are path-independent. A graph is strongly
connected iff every vertex has a rooted spanning tree. Each terminal component contributes the
basis vector `terminalBasis` (tree formula within, zero elsewhere); every steady state vanishes
outside terminal components and is a per-component multiple of these. Finiteness and nonemptiness
supply the source's `1, …, n` vertices.

Source: T. Ahsendorf, F. Wong, R. Eils, J. Gunawardena, "A framework for modelling gene
regulation which accommodates non-equilibrium mechanisms", BMC Biology (2014), Results,
"Laplacian dynamics" (Eqs. 1–4), "At thermodynamic equilibrium" (Eqs. 5–6), "Away from
equilibrium" (Eq. 7), "Non-strongly connected graphs",
https://doi.org/10.1186/s12915-014-0102-4. -/
theorem_wanted laplacian_dynamics_matrix_tree_steady_states
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (r : V) (W : V → V → ℝ)
    (hW_diag : ∀ i, W i i = 0)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) :
    (∀ i, ∑ j, laplacian W j i = 0) ∧
    (∀ u : ℝ → V → ℝ, IsMasterSolution W u → ∀ t₁ t₂ : ℝ, ∑ j, u t₁ j = ∑ j, u t₂ j) ∧
    (StronglyConnected W →
      (∀ j, 0 < treeWeight W j) ∧
      laplacian W *ᵥ treeWeight W = 0 ∧
      (∀ u, laplacian W *ᵥ u = 0 → ∃ c, ∀ j, u j = c * treeWeight W j) ∧
      ∃! u : V → ℝ, (∀ j, 0 < u j) ∧ ∑ j, u j = 1 ∧ laplacian W *ᵥ u = 0 ∧
        ∀ j, u j = treeWeight W j / ∑ k, treeWeight W k) ∧
    (StronglyConnected W ↔ ∀ j, ∃ t, IsTree W j t) ∧
    (StronglyConnected W →
      ∀ (E : Type*) [Fintype E] [DecidableEq E] (src tgt : E → V) (rate : E → ℝ) (rev : E → E),
        (∀ e, 0 < rate e) →
        (∀ e, src e ≠ tgt e) →
        IsEdgeReversal src tgt rev →
        IsSummedRates src tgt rate W →
        ∀ rho : V → ℝ, (∀ j, 0 < rho j) → rho r = 1 →
          laplacian W *ᵥ rho = 0 →
          (∀ e, rho (src e) * rate e = rho (tgt e) * rate (rev e)) →
          ∀ j, ∀ n : ℕ, ∀ v : Fin (n + 1) → V, ∀ f : Fin n → E,
            IsEdgePath src tgt r j n v f → rho j = edgePathWeight rate rev n f) ∧
    (∃ C, IsTerminal W C) ∧
    (∀ C₁ C₂, IsTerminal W C₁ → IsTerminal W C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
    (∀ C, IsTerminal W C →
      (∀ j ∈ C, 0 < terminalBasis W C j) ∧
      (∀ j, j ∉ C → terminalBasis W C j = 0) ∧
      laplacian W *ᵥ terminalBasis W C = 0) ∧
    (∀ u, laplacian W *ᵥ u = 0 →
      ∀ j, (∀ C, IsTerminal W C → j ∉ C) → u j = 0) ∧
    ∀ u, laplacian W *ᵥ u = 0 →
      ∀ C, IsTerminal W C → ∃ c, ∀ j ∈ C, u j = c * terminalBasis W C j

end WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted
