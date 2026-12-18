/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
public import MathlibExt.AlgebraicGeometry.Variety

/-! # Dimension of fibres of a dominant map of varieties -/

namespace WantedExt.AlgebraicGeometry.FibreDimension

open _root_.AlgebraicGeometry CategoryTheory

universe u

/-- **Theorem on the dimension of fibres.** Let `k` be an algebraically closed field and
let `φ : W ⟶ V` be a dominant morphism over `k` of irreducible varieties. The varieties
are separated, geometrically reduced and of finite type over `k`.

For every closed point `P` of `V` in the image of `φ`, the fibre has dimension at least
`dim W - dim V`. There is a nonempty open subset of `V` such that for every closed point
in it, the fibre is nonempty and has dimension exactly `dim W - dim V`. Here dimension
means the topological Krull dimension of the whole scheme fibre, not the dimension of
each of its components separately. The comparisons are written additively, without
subtracting in the extended dimension type.

Source: J. S. Milne, *Algebraic Geometry*, v5.10 (2008), Theorem 10.9(b), pp. 155–156,
https://www.jmilne.org/math/CourseNotes/AG510.pdf. -/
public theorem_wanted dimension_of_fibres (k : Type u) [Field k] [IsAlgClosed k]
    (W V : Scheme.{u}) [W.Over (Spec (CommRingCat.of k))] [V.Over (Spec (CommRingCat.of k))]
    [IsVariety k W] [IsVariety k V] [IrreducibleSpace W] [IrreducibleSpace V]
    (φ : W ⟶ V) [φ.IsOver (Spec (CommRingCat.of k))] [IsDominant φ] :
    (∀ P : V, IsClosed ({P} : Set V) → P ∈ Set.range (fun w : W => φ w) →
      topologicalKrullDim W ≤ topologicalKrullDim V + topologicalKrullDim (φ.fiber P)) ∧
    ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ P ∈ U, IsClosed ({P} : Set V) →
      Nonempty (φ.fiber P) ∧
        topologicalKrullDim W = topologicalKrullDim V + topologicalKrullDim (φ.fiber P)

end WantedExt.AlgebraicGeometry.FibreDimension
