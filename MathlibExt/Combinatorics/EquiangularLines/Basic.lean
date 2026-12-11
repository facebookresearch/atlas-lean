/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Equiangular lines: basic definitions

Definitions shared by the proof of the theorem of Jiang, Tidor, Yao, Zhang and Zhao on
equiangular lines with a fixed angle.

* `adjQuad G x` is the adjacency quadratic form `xᵀ A_G x`.
* `SupportedOn S x` says that `x` vanishes outside `S`.
* `topEig G S` is the largest eigenvalue of the adjacency matrix of the subgraph of `G` induced
  on `S`, written as the supremum of the Rayleigh quotient over unit vectors supported on `S`
  (it is `0` when `S` is empty).
* `gramForm G μ` is the matrix `μ I - A_G + J / 2`.
* `negGraph w α` is the graph on the index set of a family of vectors `w` whose edges join the
  pairs with inner product `-α`.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Section 3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

variable {V : Type*} [Fintype V]

/-- **Adjacency quadratic form.** For a finite simple graph $G$ with adjacency matrix $A_G$ and
a real vector $x$, `adjQuad G x` is $x^\top A_G x = \sum_{u \sim v} x_u x_v$. -/
noncomputable def adjQuad (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)

/-- **Support condition.** A real vector $x$ indexed by $V$ is supported on $S \subseteq V$ when
$x_v = 0$ for every $v \notin S$. -/
def SupportedOn (S : Set V) (x : V → ℝ) : Prop :=
  ∀ v, v ∉ S → x v = 0

/-- **Top eigenvalue of an induced subgraph.** For a finite simple graph $G$ and a vertex set
$S$, `topEig G S` is the supremum of $x^\top A_G x$ over the real vectors $x$ supported on $S$
with $x^\top x = 1$, i.e. the largest eigenvalue of the adjacency matrix of the subgraph of $G$
induced on $S$; it is $0$ when $S$ is empty (the supremum of the empty set of reals). -/
noncomputable def topEig (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : ℝ :=
  sSup (adjQuad G '' {x | SupportedOn S x ∧ x ⬝ᵥ x = 1})

/-- **Gram form of a graph.** For a finite simple graph $G$ and a real number $\mu$,
`gramForm G μ` is the matrix $\mu I - A_G + \frac12 J$, where $J$ is the all-ones matrix. -/
noncomputable def gramForm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    Matrix V V ℝ :=
  μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (1 / 2 : ℝ) • Matrix.of fun _ _ => 1

/-- **Graph of negative inner products.** For a family $(w_i)_{i \in \iota}$ of vectors in a real
inner product space and a real number $\alpha$, `negGraph w α` joins distinct indices $i \ne j$
exactly when $\langle w_i, w_j \rangle = -\alpha$. -/
def negGraph {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ι → E)
    (α : ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ inner ℝ (w i) (w j) = -α
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

noncomputable instance {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ι → E)
    (α : ℝ) : DecidableRel (negGraph w α).Adj :=
  Classical.decRel _

end MathlibExt.Combinatorics.EquiangularLines
