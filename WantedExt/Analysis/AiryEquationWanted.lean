/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

namespace MathlibExt.Analysis.AiryEquationWanted

/-- **Airy's equation.** A real-valued function `y : ℝ → ℝ` of a real variable satisfies
Airy's equation when `y` is twice differentiable — Fréchet differentiable everywhere with
Fréchet differentiable derivative — and `deriv (deriv y) x = x * y x` for every real `x`.

Source: Jiří Lebl, _Notes on Diffy Qs: Differential Equations for Engineers_, ed. 6,
version 6.11, §7.2, Example 7.2.2, p. 336 (opening equation)
(https://www.jirka.org/diffyqs/diffyqs.pdf). -/
public def_wanted AiryEquation (y : ℝ → ℝ) : { P : Prop //
  P ↔ (Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
    ∀ x : ℝ, deriv (deriv y) x = x * y x) }

end MathlibExt.Analysis.AiryEquationWanted
