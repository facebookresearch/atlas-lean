/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic

/-! # Sections of a subset of a product -/

/-- **Sections of a subset of a product.** For a subset `E : Set (X × Y)`, the two
families of sections are `E_a = {y | (a, y) ∈ E}` for each `a : X` and
`E^b = {x | (x, b) ∈ E}` for each `b : Y`, respectively.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, §5A, Definition 5.3,
p. 118, https://measure.axler.net/. -/
public def_wanted MathlibExt.MeasureTheory.productSections {X Y : Type*} (E : Set (X × Y)) :
    {sections : (X → Set Y) × (Y → Set X) //
      (∀ a : X, sections.1 a = {y : Y | (a, y) ∈ E}) ∧
      (∀ b : Y, sections.2 b = {x : X | (x, b) ∈ E})}
