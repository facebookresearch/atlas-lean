/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MathlibExt.MeasureTheory.SectionsOfRealFunctionWanted

/-- **Sections of a real function on a product.** For `f : X × Y → ℝ`, the sections of `f`
are the pair `p = (p.1, p.2)` with `p.1 : X → Y → ℝ` and `p.2 : Y → X → ℝ` satisfying
`p.1 a y = f (a, y)` for all `a : X` and `y : Y`, and `p.2 b x = f (x, b)` for all `b : Y`
and `x : X`: `p.1 a` is the section `f_a : Y → ℝ` at `a`, and `p.2 b` is the section
`f^b : X → ℝ` at `b` (S. Axler, *Measure, Integration & Real Analysis*, §5A, 5.7, p. 119;
https://measure.axler.net/). -/
def_wanted sections {X Y : Type*} (f : X × Y → ℝ) :
    { p : (X → Y → ℝ) × (Y → X → ℝ) //
      (∀ a y, p.1 a y = f (a, y)) ∧ (∀ b x, p.2 b x = f (x, b)) }

end MathlibExt.MeasureTheory.SectionsOfRealFunctionWanted
