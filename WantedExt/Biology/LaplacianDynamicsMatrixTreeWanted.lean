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
public import Domains.Biology.Dynamics.SystemsBiology

/-!
# Laplacian dynamics and matrix-tree steady states of regulatory microstates
-/

@[expose] public section

namespace WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted

open Matrix Finset
open MathlibExt.Biology.Dynamics.SystemsBiology
open scoped BigOperators

/-- The rate matrix of the summed transition rates `W`: `Q i j = W i j` for `i ≠ j` and
`Q i i = -∑_{k ≠ i} W i k`. -/
noncomputable def rateMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : Matrix V V ℝ :=
  fun i j => if i = j then -∑ k ∈ Finset.univ.erase i, W i k else W i j

/-- The Laplacian `𝓛(G)` of the summed transition rates `W`: `𝓛 j i = W i j` for `j ≠ i` and
`𝓛 i i = -∑_{k ≠ i} W i k`. Parallel edges are summed in `W`. -/
noncomputable def laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : Matrix V V ℝ :=
  fun j i => if j = i then -∑ k ∈ Finset.univ.erase i, W i k else W i j

/-- The Laplacian is the transpose of the rate matrix: `𝓛(G) = Qᵀ`, so `𝓛(G) u = 0` is
`u Q = 0`. -/
theorem laplacian_eq_transpose_rateMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : laplacian W = (rateMatrix W)ᵀ := by
  ext j i
  by_cases h : j = i
  · subst h
    simp [laplacian, rateMatrix]
  · simp [laplacian, rateMatrix, h, Ne.symm h]

/-- `u` is a trajectory of the master equation `du/dt = 𝓛(G) u`: each coordinate has
derivative given by the Laplacian applied to the current distribution. -/
def IsMasterSolution {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (u : ℝ → V → ℝ) : Prop :=
  ∀ t j, HasDerivAt (fun s => u s j) ((laplacian W *ᵥ (u t)) j) t

/-- Every positive-rate edge has a positive-rate reverse edge. -/
def Reversible {V : Type*} (W : V → V → ℝ) : Prop :=
  ∀ i j, 0 < W i j → 0 < W j i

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

/-- `i` and `j` reach each other through positive-rate edges: they lie in the same strongly
connected component. -/
def SameSCC {V : Type*} (W : V → V → ℝ) (i j : V) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < W a b) i j ∧
    Relation.ReflTransGen (fun a b => 0 < W a b) j i

/-- `C` is a strongly connected component: nonempty, pairwise mutually reachable, maximal. -/
def IsSCC {V : Type*} (W : V → V → ℝ) (C : Set V) : Prop :=
  C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, SameSCC W i j) ∧
    ∀ i ∈ C, ∀ k, SameSCC W i k → k ∈ C

/-- `C` is a terminal strongly connected component: an SCC with no positive-rate edge leaving it. -/
def IsTerminal {V : Type*} (W : V → V → ℝ) (C : Set V) : Prop :=
  IsSCC W C ∧ ∀ i ∈ C, ∀ k, 0 < W i k → k ∈ C

/-- The matrix-tree weight within `C` at `r`: for `r ∈ C`, the tree weight `treeWeight` at `r` of
the rate matrix `Q` restricted to `C` (its submatrix on the rows and columns of `C`), that is,
the sum over spanning in-trees `t` of `C` rooted at `r` of `∏_{i ∈ C, i ≠ r} Q i (t i)`; `0` for
`r ∉ C`. -/
noncomputable def treeWeightOn {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (C : Set V) (r : V) : ℝ := by
  classical
  exact if h : r ∈ C then
    treeWeight ((rateMatrix W).submatrix (Subtype.val : C → V) Subtype.val) ⟨r, h⟩ else 0

/-- The vector of a set `C` of microstates: the within-`C` tree weights `treeWeightOn` on `C` and
`0` elsewhere. -/
noncomputable def terminalBasis {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (C : Set V) : V → ℝ := by
  classical
  exact fun j => if j ∈ C then treeWeightOn W C j else 0

/-- **Laplacian dynamics and matrix-tree steady states of regulatory microstates.**

Microstates are a finite nonempty type `V` (`[Fintype V]`, `[Nonempty V]`) with reference `r`
(the source's microstate `1`); `W i j ≥ 0` with `W i i = 0` is the summed transition rate from
`i` to `j` (an edge exactly when positive). The Laplacian is `laplacian`, the transpose of the rate
matrix `Q = rateMatrix W` (`laplacian_eq_transpose_rateMatrix`); steady states are
`laplacian W *ᵥ u = 0`, and `∑ j, 𝓛 j i = 0` is `𝟙ᵀ 𝓛 = 0`. Trajectories `IsMasterSolution`
satisfy `du/dt = 𝓛(G) u` coordinatewise via `HasDerivAt` and conserve total probability between
any two times. When the graph is strongly connected (`IsIrreducible Q`), the kernel is spanned by
the positive matrix-tree weights `treeWeight Q`; the normalized weights are the unique
steady-state probabilities. At
equilibrium, individual edges `E` with endpoints `src`, `tgt`, positive rates `rate` and reverse
pairing `rev` (`IsEdgeReversal`, summing to `W` via `IsSummedRates`) are pairwise balanced
(`rho (src e) * rate e = rho (tgt e) * rate (rev e)`); the weights with `ρ r = 1` equal the
reversible edge-path products `edgePathWeight`, hence are path-independent. A graph is strongly
connected iff every vertex is the root of a spanning in-tree (`IsInTree`) of positive-rate
edges. Each terminal component contributes the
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
    (IsIrreducible (rateMatrix W) →
      (∀ j, 0 < treeWeight (rateMatrix W) j) ∧
      laplacian W *ᵥ treeWeight (rateMatrix W) = 0 ∧
      (∀ u, laplacian W *ᵥ u = 0 → ∃ c, ∀ j, u j = c * treeWeight (rateMatrix W) j) ∧
      ∃! u : V → ℝ, (∀ j, 0 < u j) ∧ ∑ j, u j = 1 ∧ laplacian W *ᵥ u = 0 ∧
        ∀ j, u j = treeWeight (rateMatrix W) j / ∑ k, treeWeight (rateMatrix W) k) ∧
    (IsIrreducible (rateMatrix W) ↔
      ∀ j, ∃ t, IsInTree j t ∧ ∀ i, i ≠ j → 0 < rateMatrix W i (t i)) ∧
    (IsIrreducible (rateMatrix W) →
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
