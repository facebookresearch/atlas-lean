/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralArcHypercoverModels
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Matching limits over qcqs schemes

Scheme pullbacks of qcqs schemes are qcqs. Thus the slice over a qcqs scheme has pullbacks
and a terminal object, hence finite limits. The matching diagram is finite: its objects are
simplex maps into `[n]` with source degree strictly less than `n`.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace MathlibExt.AlgebraicGeometry.GeneralArcCoverModels

/-- The category of quasi-compact quasi-separated schemes has pullbacks, computed as scheme
fiber products. Both structure maps are quasi-compact and quasi-separated, and those properties
are stable under base change.

Sources: Mathlib, `Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated` and
`Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact`. -/
public instance QcqsScheme.hasPullbacks : HasPullbacks QcqsScheme := by
  let ff : forgetScheme.FullyFaithful := { preimage := fun f ↦ f }
  let := ff.full
  let := ff.faithful
  refine @hasPullbacks_of_hasLimit_cospan QcqsScheme _ ?_
  intro A B S f g
  let f' : A.scheme ⟶ S.scheme := f
  let g' : B.scheme ⟶ S.scheme := g
  let P : QcqsScheme := {
    scheme := pullback (C := _root_.AlgebraicGeometry.Scheme.{0}) f' g'
    compact := inferInstance
    quasiSeparated := _root_.AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated
      (pullback.fst f' g') }
  let p : P ⟶ A := pullback.fst f' g'
  let q : P ⟶ B := pullback.snd f' g'
  apply IsPullback.hasPullback (fst := p) (snd := q)
  apply IsPullback.of_map_of_faithful forgetScheme
  exact IsPullback.of_hasPullback f' g'

end MathlibExt.AlgebraicGeometry.GeneralArcCoverModels

namespace MathlibExt.AlgebraicGeometry.GeneralArcHypercoverModels

open GeneralArcCoverModels

private noncomputable instance matchingFinCategory (n : ℕ) : FinCategory (MatchingIndex n) where
  fintypeObj := by
    let index (s : Σ k : Fin n, ⦋k.val⦌ ⟶ ⦋n⦌) : MatchingIndex n := {
      left := ⟨PUnit.unit⟩
      right := ⟨op ⦋s.1.val⦌, s.1.isLt⟩
      hom := s.2.op }
    haveI : Finite (MatchingIndex n) := Finite.of_surjective index fun a ↦
      ⟨⟨⟨a.right.obj.unop.len, a.right.property⟩, a.hom.unop⟩, (StructuredArrow.eq_mk a).symm⟩
    exact Fintype.ofFinite _
  fintypeHom a b := by
    let forget (u : a ⟶ b) : b.right.obj.unop ⟶ a.right.obj.unop := u.right.hom.unop
    haveI : Finite (a ⟶ b) := Finite.of_injective forget fun _ _ h ↦
      StructuredArrow.hom_ext _ _ ((lowerDegree n).ι.map_injective (congrArg Quiver.Hom.op h))
    exact Fintype.ofFinite _

/-- The actual lower-degree relative matching limits exist for every degree of a qcqs simplicial over-object. -/
@[instance_reducible] public def native_qcqs_matching_limits {X : QcqsScheme}
    (H : SimplicialObject (Over X)) : ∀ n : ℕ, HasLimit (matchingDiagram H n) := by
  intro n
  have : HasTerminal (Over X) := Over.over_hasTerminal X
  have : HasFiniteLimits (Over X) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  infer_instance

end MathlibExt.AlgebraicGeometry.GeneralArcHypercoverModels
