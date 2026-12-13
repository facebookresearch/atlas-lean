/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import MathlibExt.AlgebraicGeometry.QuiverGIT

namespace WantedExt.Algebra.QuiverRepresentationWanted

open MathlibExt.AlgebraicGeometry.QuiverGIT

universe u v

/-- **Representation of a finite quiver.** Let $Q$ be a finite quiver with vertex set $I$,
arrow set $H$, source $s$ and target $t$, and let $k$ be any field. A representation $V$
assigns a $k$-vector space $V_i$ of arbitrary dimension to each $i \in I$ and a
$k$-linear map $V_h : V_{s(h)} \to V_{t(h)}$ to each $h \in H$.

Source: H. Krause, *Representations of quivers via reflection functors*,
https://arxiv.org/pdf/0804.1428v2, §1.2, p. 2. -/
def_wanted representation (Q : FiniteQuiver) (k : Type u) [Field k] :
    Σ V : Q.Vertex → ModuleCat.{v} k,
      { arrowMap : (h : Q.Arrow) → V (Q.source h) → V (Q.target h) //
        ∀ h : Q.Arrow, IsLinearMap k (arrowMap h) }

private def morphism (Q : FiniteQuiver) (k : Type u) [Field k]
    (V W : DefWanted.Val (representation.{u, v} Q k)) :=
  { f : (i : Q.Vertex) → V.1 i → W.1 i //
    (∀ i : Q.Vertex, IsLinearMap k (f i)) ∧
      ∀ h : Q.Arrow,
        W.2.1 h ∘ f (Q.source h) = f (Q.target h) ∘ V.2.1 h }

private def isomorphism (Q : FiniteQuiver) (k : Type u) [Field k]
    (V W : DefWanted.Val (representation.{u, v} Q k)) :=
  { f : morphism Q k V W // ∀ i : Q.Vertex, Function.Bijective (f.1 i) }

end WantedExt.Algebra.QuiverRepresentationWanted
