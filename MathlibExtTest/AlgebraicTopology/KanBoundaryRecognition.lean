/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanComplexBoundaryRLPRecognition

/-!
# Clients of strict fibration exactness and Kan boundary recognition

The original strict fiber, sequence maps, basepoints, arbitrary degrees and
Kan/fibration hypotheses are retained throughout the lifting criteria.
-/

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

noncomputable section

example (S : SSet.FibrationSequence.{u}) (n : ℕ) : S.ExactSegment n :=
  S.exactSegment n

example {S T : SSet.FibrationSequence.{u}} (f : SSet.FibrationSequenceHom S T)
    {n : ℕ} (q : SSet.KanComplex.π (n + 1) S.B S.b) :
    SSet.KanComplex.π.map f.fiberMap f.fiberMap_app_basePoint n
      (S.connectingMap n q) =
      T.connectingMap n (SSet.KanComplex.π.map f.baseMap f.base_pt (n + 1) q) :=
  SSet.FibrationSequence.connectingMap_naturality f q

example {S T U : SSet.FibrationSequence.{u}} (f : SSet.FibrationSequenceHom S T)
    (g : SSet.FibrationSequenceHom T U) : (f.comp g).fiberMap = f.fiberMap ≫ g.fiberMap :=
  SSet.FibrationSequenceHom.comp_fiberMap f g

example {S : SSet.FibrationSequence.{u}} {n : ℕ} (q : SSet.KanComplex.π n S.E S.e)
    (hq : SSet.KanComplex.π.map S.p S.hb n q = 1) :
    ∃ r : SSet.KanComplex.π n S.fiber S.fiberPoint,
      SSet.KanComplex.π.map S.fiberIncl rfl n r = q :=
  S.exactness_at_E q hq

example {X Y : SSet.{u}} {f : X ⟶ Y} [SSet.KanComplex X] [SSet.KanComplex Y]
    [Fibration f] (hf : SSet.KanComplex.W f) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, f.app _ x = y :=
  SSet.KanComplex.W.exists_vertex_over hf y

example {X Y : SSet.{u}} {f : X ⟶ Y} [SSet.KanComplex X] [SSet.KanComplex Y]
    [Fibration f] (hf : SSet.KanComplex.W f) (y : Y _⦋0⦌) (n : ℕ)
    (x : (SSet.Subcomplex.fiber f y : SSet.{u}) _⦋0⦌) :
    Subsingleton (SSet.KanComplex.π n (SSet.Subcomplex.fiber f y : SSet.{u}) x) :=
  SSet.subsingleton_π_fiber_of_W_fibration hf y n x

example {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} [Fibration f] (hf : SSet.KanComplex.W f) {n : ℕ}
    (top : (SSet.boundary n : SSet.{u}) ⟶ X) :
    HasLiftingPropertyFixedTop (SSet.boundary n).ι f top :=
  SSet.KanComplex.W.hasLiftingPropertyFixedTop hf top

example {X Y : SSet.{u}} {f : X ⟶ Y} [Fibration f] {n : ℕ}
    {top : (∂Δ[n] : SSet.{u}) ⟶ X} {bottom : Δ[n] ⟶ Y}
    (sq : CommSq top (SSet.boundary n).ι f bottom) :
    ∃ (y : Y _⦋0⦌) (top' : (∂Δ[n] : SSet.{u}) ⟶ X)
      (sq' : CommSq top' (SSet.boundary n).ι f (SSet.const y)),
      top' ≫ f = SSet.const y ∧ (sq.HasLift ↔ sq'.HasLift) :=
  SSet.CommSq.exists_const_base_reduction sq

example {X Y : SSet.{u}} {f : X ⟶ Y} [SSet.KanComplex X] [SSet.KanComplex Y]
    (hf : SSet.modelCategoryQuillen.I.{u}.rlp f) : SSet.KanComplex.W f :=
  SSet.KanComplex.W.of_rlp_I hf

example {X Y : SSet.{u}} (f : X ⟶ Y) [SSet.KanComplex X] [SSet.KanComplex Y]
    [Fibration f] : SSet.modelCategoryQuillen.I.{u}.rlp f ↔ SSet.KanComplex.W f :=
  SSet.KanComplex.I_rlp_iff_W_of_fibration f
