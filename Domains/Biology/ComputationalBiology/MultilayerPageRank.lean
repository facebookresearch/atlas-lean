/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Local and global PageRank centralities of multilayer networks

The MultiCens centrality measures on a multi-tissue gene network, viewed as a
multilayer network with `L` layers (tissues) over `n` genes, and their
convergence theorem: each fixed-point equation has a unique solution, reached
by its defining iteration from any starting vector.
-/

@[expose] public section

namespace WantedExt.Biology.MultilayerPageRankWanted

open scoped Topology Matrix ENNReal

/-- The all-ones vector on the `n * L` gene-tissue nodes. -/
def allOnesVec (n L : ℕ) : Fin n × Fin L → ℝ := fun _ => 1

open Classical in
/-- The restriction `1⁽ⁱ⁾` of the all-ones vector to layer `i`: one on the
nodes of layer `i`, zero elsewhere. -/
def layerIndicator (n L : ℕ) (i : Fin L) : Fin n × Fin L → ℝ :=
  fun x => if x.2 = i then 1 else 0

open Classical in
/-- The matrix `A⁽ⁱ⁾`: the matrix `A` with all column blocks except block `i`
set to zero. -/
def colBlockZero (n L : ℕ) (A : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (i : Fin L) : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ :=
  fun x y => if y.2 = i then A x y else 0

open Classical in
/-- The indicator `1_{Q}` of a set `Q` of query genes in layer `i`: one on
the nodes `(g, i)` with `g ∈ Q`, zero elsewhere. -/
def queryIndicator (n L : ℕ) (i : Fin L) (Q : Finset (Fin n)) :
    Fin n × Fin L → ℝ :=
  fun x => if x.2 = i ∧ x.1 ∈ Q then 1 else 0

/-- The spectral radius `ρ(M)` of a real matrix, via its complexification. -/
noncomputable def matrixSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (M.map (algebraMap ℝ ℂ))

end WantedExt.Biology.MultilayerPageRankWanted
