/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.WithBot
public import Mathlib.SetTheory.Cardinal.ToNat

/-! # Veblen–Young projective space -/

@[expose] public section

universe u

namespace WantedExt.Geometry.VeblenYoungProjectiveSpaceWanted

structure ProjectiveSpaceData (Point : Type u) where
  isSpace : Set (Set Point) → Prop
  isSubspace : Set (Set Point) → Set Point → Prop
  dimension : Set (Set Point) → Set Point → WithBot Cardinal.{u}

def projectiveSpan {Point : Type u} (isSubspace : Set Point → Prop)
    (B : Set Point) : Set Point :=
  ⋂₀ {S : Set Point | isSubspace S ∧ B ⊆ S}

def IsMinimalGeneratingSet {Point : Type u} (isSubspace : Set Point → Prop)
    (S B : Set Point) : Prop :=
  B ⊆ S ∧ projectiveSpan isSubspace B = S ∧
    ∀ C : Set Point, C ⊆ B → projectiveSpan isSubspace C = S → C = B

noncomputable def dimensionOfCardinality (κ : Cardinal.{u}) : WithBot Cardinal.{u} :=
  if κ = 0 then ⊥
  else if κ < Cardinal.aleph0 then
    ((κ.toNat - 1 : ℕ) : Cardinal.{u})
  else κ

/-- **Veblen–Young projective space.** For a type of points and a collection of lines,
each a set of points, the space predicate holds exactly when:
(1) every two distinct points lie on a unique line;
(2) for four pairwise distinct points A, B, C, D, if their joining lines AB and CD
intersect, then their joining lines AC and BD intersect; and
(3) every line contains three pairwise distinct points.

The subspace predicate holds exactly when a set contains every joining line of
two distinct members. The span of a set is the intersection of all subspaces
containing it. A generating subset B of S is minimal when no proper subset of B
has span S. For a projective subspace S, its dimension is one less than the
cardinality of a minimal generating subset. Dimensions take values in
`WithBot Cardinal`: bottom represents −1, a nonzero finite cardinal n gives n − 1,
and an infinite cardinal κ gives κ. In particular, the empty set has dimension
−1 and every singleton has dimension 0. No finiteness assumption is imposed.

Sources: O. Veblen and J. W. Young,
[Projective Geometry, Vol. 1](https://archive.org/details/projectivegeomet01vebluoft),
Ginn and Company, 1910, Ch. I, §§1–4, pp. 16–24; F. Buekenhout and A. M. Cohen,
[Diagram Geometry](https://doi.org/10.1007/978-3-642-34453-4),
Springer, 2013, Ch. 2, §2.1. -/
public def_wanted veblenYoungProjectiveSpace (Point : Type u) :
    {data : ProjectiveSpaceData Point //
      (∀ L : Set (Set Point), data.isSpace L ↔
        (∀ A B : Point, A ≠ B →
          ∃! ℓ : Set Point, ℓ ∈ L ∧ A ∈ ℓ ∧ B ∈ ℓ) ∧
        (∀ A B C D : Point,
          A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
          ∀ ℓAB ℓCD ℓAC ℓBD : Set Point,
            ℓAB ∈ L → ℓCD ∈ L → ℓAC ∈ L → ℓBD ∈ L →
            A ∈ ℓAB → B ∈ ℓAB → C ∈ ℓCD → D ∈ ℓCD →
            A ∈ ℓAC → C ∈ ℓAC → B ∈ ℓBD → D ∈ ℓBD →
            (ℓAB ∩ ℓCD).Nonempty → (ℓAC ∩ ℓBD).Nonempty) ∧
        (∀ ℓ ∈ L, ∃ A B C : Point,
          A ∈ ℓ ∧ B ∈ ℓ ∧ C ∈ ℓ ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C)) ∧
      (∀ (L : Set (Set Point)) (S : Set Point), data.isSubspace L S ↔
        ∀ P Q : Point, P ∈ S → Q ∈ S → P ≠ Q →
          ∀ ℓ ∈ L, P ∈ ℓ → Q ∈ ℓ → ℓ ⊆ S) ∧
      (∀ L : Set (Set Point), data.isSpace L →
        ∀ S : Set Point, data.isSubspace L S →
          ∀ d : WithBot Cardinal.{u}, data.dimension L S = d ↔
            ∃ B : Set Point, IsMinimalGeneratingSet (data.isSubspace L) S B ∧
              d = dimensionOfCardinality (Cardinal.mk B))}

end WantedExt.Geometry.VeblenYoungProjectiveSpaceWanted
