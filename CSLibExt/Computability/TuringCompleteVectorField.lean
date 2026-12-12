/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.Turing.SingleTape.Classes
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Turing-complete vector fields

This file defines Turing completeness for smooth vector fields on manifolds. The computational
model is CSLib's deterministic single-tape Turing machine: its `Option Symbol` tape alphabet uses
`none` as the blank symbol, and `BiTape Symbol` consists of tapes with finite nonblank support.

The predicates describing computable points and computable open sets are parameters because an
arbitrary manifold has no canonical effective presentation.
-/

@[expose] public section

set_option autoImplicit false

open Cslib.Turing Relation Set
open scoped ContDiff Manifold

namespace CSLibExt.Computability

/-- A prescribed tape window of radius `radius`. The entry `left i` is the symbol at position
`-(i + 1)`, `head` is the symbol at position `0`, and `right i` is the symbol at position `i + 1`.
The blank symbol is `none`. -/
structure OutputWindow (Symbol : Type*) (radius : ℕ) where
  left : Fin radius → Option Symbol
  head : Option Symbol
  right : Fin radius → Option Symbol

namespace OutputWindow

/-- A tape has the symbols prescribed by `window` at positions from `-radius` through `radius`.
The lists underlying the left and right halves of a `BiTape` are ordered outwards from the head;
positions past either list are blank. -/
def Matches {Symbol : Type*} {radius : ℕ} (window : OutputWindow Symbol radius)
    (tape : BiTape Symbol) : Prop :=
  tape.head = window.head ∧
    (∀ i : Fin radius, tape.left.toList.getD i.1 none = window.left i) ∧
    ∀ i : Fin radius, tape.right.toList.getD i.1 none = window.right i

end OutputWindow

/-- A single-tape Turing machine halts from `input` with the prescribed finite tape window.

Unlike `SingleTapeTM.Outputs`, this starts from an arbitrary finitely supported bidirectional tape
and allows the halting head to be anywhere in the output. This is the input and output convention
used in the definition of a Turing-complete vector field. -/
def HaltsWithOutputWindow {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : SingleTapeTM Symbol) (input : BiTape Symbol) {radius : ℕ}
    (output : OutputWindow Symbol radius) : Prop :=
  ∃ c : tm.Cfg,
    ReflTransGen tm.TransitionRelation ⟨some tm.q₀, input⟩ c ∧
      c.state = none ∧ output.Matches c.BiTape

/-- The positive trajectory of a smooth vector field `X` through `p` reaches `U`.

A witness consists of a nonnegative time and an integral-curve segment on the closed interval from
zero to that time. Thus the definition does not assume that the vector field is complete. -/
def Reaches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (X : ContMDiffSection I E ∞ (fun x : M ↦ TangentSpace I x)) (p : M) (U : Set M) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ∃ γ : ℝ → M,
    γ 0 = p ∧ IsMIntegralCurveOn γ (fun x ↦ X x) (Icc 0 t) ∧ γ t ∈ U

/-- A smooth vector field is **Turing complete** relative to chosen notions of computable points
and computable open sets if every finite-output halting problem is exactly a positive-trajectory
reachability problem.

For every radius, finite single-tape machine alphabet, machine, finitely supported input tape, and
prescribed output symbols at positions `-radius, …, radius`, there must be a computable point `p`
and a computable open set `U` such that the positive trajectory through `p` meets `U` exactly when
the machine halts with those output symbols. The alphabet is `Option Symbol`: `none` is the blank
symbol, so `[Inhabited Symbol]` ensures that it contains at least the blank and one nonblank symbol.

The predicates `isComputablePoint` and `isComputableOpenSet` express the effective presentation of
the manifold: for example, on a computable metric manifold they can say that a point or a basis
presentation of an open set can be approximated to arbitrary precision by a Turing machine.

This is Definition 2.1 of R. Cardona, E. Miranda and D. Peralta-Salas, *Turing universality of the
incompressible Euler equations and a conjecture of Moore*, International Mathematics Research
Notices 2022(22), 18092–18109 (arXiv:2104.04356v1, §2), together with the explicit-constructibility
convention in R. Cardona, E. Miranda and D. Peralta-Salas, *Computability and Beltrami fields in
Euclidean space*, Journal de Mathématiques Pures et Appliquées 169 (2023), 50–81
(arXiv:2111.03559v3, Definition 7 and the following paragraph). -/
def IsTuringCompleteVectorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (isComputablePoint : M → Prop) (isComputableOpenSet : Set M → Prop)
    (X : ContMDiffSection I E ∞ (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ (radius : ℕ) (Symbol : Type) (_ : Inhabited Symbol) (_ : Fintype Symbol)
      (tm : SingleTapeTM Symbol) (input : BiTape Symbol) (output : OutputWindow Symbol radius),
    ∃ p : M, ∃ U : Set M,
      isComputablePoint p ∧ IsOpen U ∧ isComputableOpenSet U ∧
        (Reaches X p U ↔ HaltsWithOutputWindow tm input output)

end CSLibExt.Computability
