/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurability of sections of a product-measurable set

For measurable spaces `X` and `Y` and a set `E ⊆ X × Y` in the product σ-algebra, every
section `E_a = {y | (a, y) ∈ E}` at a fixed first coordinate is measurable in `Y`, and every
section `E^b = {x | (x, b) ∈ E}` at a fixed second coordinate is measurable in `X`.

The sections are the preimages of `E` under the measurable slice maps `y ↦ (a, y)` and
`x ↦ (x, b)`, so both claims follow from Mathlib's `measurable_prodMk_left` and
`measurable_prodMk_right`.
-/

@[expose] public section

namespace MeasurableSet

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Measurability of sections of a set.** Let $(X,\mathcal S)$ and $(Y,\mathcal T)$ be
measurable spaces, and let $E$ belong to the product σ-algebra $\mathcal S\otimes\mathcal T$.
For every $a\in X$ the section $E_a=\{y\in Y:(a,y)\in E\}$ belongs to $\mathcal T$, and for
every $b\in Y$ the section $E^b=\{x\in X:(x,b)\in E\}$ belongs to $\mathcal S$.

Source: D. Penneys, Ohio State Math 6211, *Products and Differentiation*,
https://people.math.osu.edu/penneys.2/archive/6211/ProductsAndDifferentiation.pdf (archived PDF
of 10 December 2020), Proposition 3.9.3, p. 70. See also Sheldon Axler, *Measure, Integration &
Real Analysis*, GTM 282, https://measure.axler.net/MIRA.pdf, §5A, 5.6, p. 118.

The proof composes the measurability of `E` with that of the two slice maps instead of the
source's good-sets argument. -/
theorem sections {E : Set (X × Y)} (hE : MeasurableSet E) :
    (∀ a : X, MeasurableSet {y : Y | (a, y) ∈ E}) ∧
      ∀ b : Y, MeasurableSet {x : X | (x, b) ∈ E} :=
  ⟨fun _ => hE.preimage measurable_prodMk_left, fun _ => hE.preimage measurable_prodMk_right⟩

end MeasurableSet
