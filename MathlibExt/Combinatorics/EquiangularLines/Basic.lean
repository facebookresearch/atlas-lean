/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Equiangular lines: spectral definitions

Spectral definitions for finite simple graphs, shared by the proof of the theorem of Jiang,
Tidor, Yao, Zhang and Zhao on equiangular lines with a fixed angle.

* `adjQuad G x` is the adjacency quadratic form `xᵀ A_G x`.
* `SupportedOn S x` says that `x` vanishes outside `S`.
* `topEig G S` is the largest eigenvalue of the adjacency matrix of the subgraph of `G` induced
  on `S`, written as the supremum of the Rayleigh quotient over unit vectors supported on `S`
  (it is `0` when `S` is empty).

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

end MathlibExt.Combinatorics.EquiangularLines
