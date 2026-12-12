/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Probability.Statistics.GaussianGraphicalModel

/-!
# Hierarchical graphical lasso on a finite tree

The objective combines an off-diagonal penalized Gaussian log likelihood at each leaf with
one squared Frobenius penalty for every directed parent-to-child edge of the hierarchy.
No likelihood is attached to internal vertices. This module specifies the optimization
problem, not a fitting procedure.

Source: E. Pierson, the GTEx Consortium, D. Koller, A. Battle and S. Mostafavi,
*Sharing and Specificity of Co-expression Networks across 35 Human Tissues*,
PLOS Computational Biology 11(5) (2015), e1004220, <https://doi.org/10.1371/journal.pcbi.1004220>,
p. 13, “Optimization of Networks Given Hierarchy”.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.HierarchicalGraphicalLasso

open MathlibExt.Probability.Statistics.GaussianGraphicalModel (gaussLogLik)

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- A binary hierarchy is a rooted tree with edges oriented from parents to children and
exactly two children at every nonleaf vertex.

Source: Pierson et al. (2015), <https://doi.org/10.1371/journal.pcbi.1004220>, Fig. 1
and p. 13, “Optimization of Networks Given Hierarchy”. -/
def IsBinaryHierarchy (G : Digraph V) [DecidableRel G.Adj] (root : V) : Prop :=
  G.IsRootedTree root ∧
    ∀ v, v ∈ G.leaves ∨ (Finset.univ.filter fun u => G.Adj v u).card = 2

/-- Assign a matrix to each vertex. Leaf matrices must belong to the finite domain of the
log-determinant term: on the positive-semidefinite cone this means positive definiteness.
Internal matrices have no such constraint.

Source: Pierson et al. (2015), <https://doi.org/10.1371/journal.pcbi.1004220>, p. 13.
The displayed constraint is semidefiniteness at the leaves; singular leaves do not have
finite log determinant. This family excludes them rather than using `Real.log 0`. -/
structure LeafPrecisionFamily (G : Digraph V) (ι : Type*) [DecidableRel G.Adj] where
  matrix : V → Matrix ι ι ℝ
  posDef_leaf : ∀ v ∈ G.leaves, (matrix v).PosDef

/-- The hierarchical graphical-lasso objective on a family with finite leaf log determinants.
The term at leaf `v` is `n v / 2` times its Gaussian log likelihood for covariance `cov v`,
minus `sparsity v` times the sum of absolute off-diagonal entries. The global weight
`coupling` multiplies the sum, over parent–child edges, of the squared differences of all
matrix entries. There is no parent term for the root of a rooted tree.

Source: Pierson et al. (2015), <https://doi.org/10.1371/journal.pcbi.1004220>, p. 13,
“Optimization of Networks Given Hierarchy”. The trace in `gaussLogLik` uses the opposite
factor order from the display, with the same value by cyclicity of trace. -/
noncomputable def objective (G : Digraph V) [DecidableRel G.Adj]
    (n : V → ℕ) (cov : V → Matrix ι ι ℝ) (sparsity : V → ℝ) (coupling : ℝ)
    (S : LeafPrecisionFamily G ι) : ℝ :=
  (∑ v ∈ G.leaves, (((n v : ℝ) / 2) * gaussLogLik (cov v) (S.matrix v) -
    sparsity v * (∑ i, ∑ j ∈ Finset.univ.erase i, |S.matrix v i j|))) -
    coupling * (∑ v, ∑ u ∈ G.parentsOf v, ∑ i, ∑ j, (S.matrix v i j - S.matrix u i j) ^ 2)

/-- A hierarchical graphical-lasso estimate maximizes the objective over all families on
the given binary hierarchy with finite leaf log determinants. This predicate does not
assert that a maximizer exists.

Source: Pierson et al. (2015), <https://doi.org/10.1371/journal.pcbi.1004220>, p. 13,
“Optimization of Networks Given Hierarchy”. -/
def IsEstimate (G : Digraph V) [DecidableRel G.Adj] (root : V)
    (n : V → ℕ) (cov : V → Matrix ι ι ℝ) (sparsity : V → ℝ) (coupling : ℝ)
    (S : LeafPrecisionFamily G ι) : Prop :=
  IsBinaryHierarchy G root ∧
    ∀ T : LeafPrecisionFamily G ι,
      objective G n cov sparsity coupling T ≤ objective G n cov sparsity coupling S

end Domains.Biology.Transcriptomics.HierarchicalGraphicalLasso
