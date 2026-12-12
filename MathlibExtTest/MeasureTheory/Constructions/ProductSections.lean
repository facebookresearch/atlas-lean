/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.ProductSections
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open Set

-- The strict upper half-plane is Borel; its section at `a` is the open ray above `a`.
example (a : ℝ) : MeasurableSet {y : ℝ | (a, y) ∈ {p : ℝ × ℝ | p.1 < p.2}} :=
  (measurableSet_lt measurable_fst measurable_snd).sections.1 a

-- Its section at `b` is the open ray below `b`, measurable on the first axis.
example (b : ℝ) : MeasurableSet {x : ℝ | (x, b) ∈ {p : ℝ × ℝ | p.1 < p.2}} :=
  (measurableSet_lt measurable_fst measurable_snd).sections.2 b

-- The two sections really are the two rays, and they differ.
example : {y : ℝ | ((0 : ℝ), y) ∈ {p : ℝ × ℝ | p.1 < p.2}} = Ioi 0 ∧
    {x : ℝ | (x, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 < p.2}} = Iio 0 := by
  constructor <;> ext <;> simp

-- Sections of the diagonal are singletons, on spaces with different σ-algebras per axis.
example (a : ℕ) : MeasurableSet {y : ℕ | (a, y) ∈ {p : ℕ × ℕ | p.1 = p.2}} :=
  (measurableSet_eq_fun measurable_fst measurable_snd).sections.1 a

-- A rectangle `s ×ˢ t` has section `t` at a point of `s` and `∅` elsewhere.
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {s : Set X} {t : Set Y}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (a : X) :
    MeasurableSet {y : Y | (a, y) ∈ s ×ˢ t} :=
  (hs.prod ht).sections.1 a
