/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Top eigenvalues of adjacency matrices

Rayleigh-quotient facts about `topEig G S`, the largest eigenvalue of the adjacency matrix of the
subgraph of a finite simple graph `G` induced on a vertex set `S`.

## Main results

* `adjQuad_le_topEig`: $x^\top A_G x \le \lambda_1(G[S])\, x^\top x$ for $x$ supported on $S$.
* `exists_nonneg_eq_topEig`: the supremum is attained at a nonnegative unit vector.
* `mulVec_eq_topEig_smul`: a vector attaining it is an eigenvector on $S$.
* `adjMatrix_pow_apply_self_le`: the number of closed walks of length $2r$ at $v$ is at most
  $\lambda_1(G_r(v))^{2r}$, where $G_r(v)$ is the subgraph induced on the ball of radius $r$.
* `finrank_ker_mul_pow_le_trace`: $\dim\ker(\mu I - A_G)\,\mu^{2s} \le \operatorname{tr} A_G^{2s}$.
* `spectralRadius_adjMatrix`: the spectral radius of $A_G$ is `topEig G univ`.
* `topEig_induce`: `topEig` of an induced subgraph is `topEig` of its vertex set.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Rayleigh bound.** For $x$ supported on $S$, $x^\top A_G x \le \lambda_1(G[S])\,x^\top x$,
where $\lambda_1(G[S])$ is `topEig G S`. -/
theorem adjQuad_le_topEig {S : Set V} {x : V → ℝ} (hx : SupportedOn S x) :
    adjQuad G x ≤ topEig G S * (x ⬝ᵥ x) := by
  sorry

/-- **Nonnegativity.** `topEig G S` is nonnegative. -/
theorem topEig_nonneg (S : Set V) : 0 ≤ topEig G S := by
  sorry

/-- **Monotonicity.** `topEig G S` is monotone in $S$. -/
theorem topEig_mono {S T : Set V} (h : S ⊆ T) : topEig G S ≤ topEig G T := by
  sorry

/-- **Absolute values.** $|x^\top A_G x| \le |x|^\top A_G |x|$, where $|x|$ is the entrywise
absolute value. -/
theorem abs_adjQuad_le (x : V → ℝ) : |adjQuad G x| ≤ adjQuad G (fun v => |x v|) := by
  sorry

/-- **Perron vector.** For nonempty $S$ there is a nonnegative unit vector supported on $S$
attaining `topEig G S`. -/
theorem exists_nonneg_eq_topEig {S : Set V} (hS : S.Nonempty) :
    ∃ x : V → ℝ, SupportedOn S x ∧ (∀ v, 0 ≤ x v) ∧ x ⬝ᵥ x = 1 ∧ adjQuad G x = topEig G S := by
  sorry

/-- **Maximizers are eigenvectors.** If $x$ is supported on $S$ and
$x^\top A_G x = \lambda_1(G[S])\,x^\top x$, then $(A_G x)_v = \lambda_1(G[S])\,x_v$ for every
$v \in S$. -/
theorem mulVec_eq_topEig_smul {S : Set V} {x : V → ℝ} (hx : SupportedOn S x)
    (h : adjQuad G x = topEig G S * (x ⬝ᵥ x)) :
    ∀ v ∈ S, (G.adjMatrix ℝ *ᵥ x) v = topEig G S * x v := by
  sorry

/-- **Closed walks stay in a ball.** For a vertex $v$ and $r \in \mathbb{N}$, the number
$(A_G^{2r})_{vv}$ of closed walks of length $2r$ at $v$ is at most $\lambda_1(G_r(v))^{2r}$,
where $G_r(v)$ is the subgraph induced on the vertices at distance at most $r$ from $v$. -/
theorem adjMatrix_pow_apply_self_le [DecidableEq V] (v : V) (r : ℕ) :
    (G.adjMatrix ℝ ^ (2 * r)) v v ≤ topEig G {u | G.edist v u ≤ r} ^ (2 * r) := by
  sorry

/-- **Multiplicity and traces.** For real $\mu$ and $s \in \mathbb{N}$,
$\dim\ker(\mu I - A_G)\cdot\mu^{2s} \le \operatorname{tr}(A_G^{2s})$. -/
theorem finrank_ker_mul_pow_le_trace [DecidableEq V] (μ : ℝ) (s : ℕ) :
    (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))) :
        ℝ) * μ ^ (2 * s) ≤ ∑ v, (G.adjMatrix ℝ ^ (2 * s)) v v := by
  sorry

/-- **Spectral radius.** The spectral radius of the adjacency matrix of $G$ over $\mathbb{R}$ is
`topEig G univ`, the largest adjacency eigenvalue. -/
theorem spectralRadius_adjMatrix :
    spectralRadius ℝ (G.adjMatrix ℝ) = ENNReal.ofReal (topEig G Set.univ) := by
  sorry

/-- **Induced subgraphs.** The largest adjacency eigenvalue of the subgraph induced on a finite
vertex set $S$ is `topEig G S`. -/
theorem topEig_induce (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] :
    topEig (G.induce (S : Set V)) Set.univ = topEig G S := by
  sorry

end MathlibExt.Combinatorics.EquiangularLines
