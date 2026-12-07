/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Order

open scoped ComplexOrder

namespace WantedExt.Probability.CStarProbabilitySpace

/-- The predicate specifying that `(A, φ)` is a C*-probability space: `A` is a unital complex
C*-algebra and `φ` is a complex-linear, positive functional with `φ 1 = 1`. Positivity means
that `φ (star a * a)` is real and nonnegative for every `a : A`, as expressed by the complex
order. The subtype specifies the predicate by these conditions.

Source: G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*
(2010), Chapter 5, §5.2, Definitions 5.2.9 and 5.2.11,
https://doi.org/10.1017/CBO9780511801334. -/
public def_wanted isCStarProbabilitySpace (A : Type*) [CStarAlgebra A] :
    { P : (A →ₗ[ℂ] ℂ) → Prop //
      ∀ φ : A →ₗ[ℂ] ℂ, P φ ↔ (∀ a : A, 0 ≤ φ (star a * a)) ∧ φ 1 = 1 }

end WantedExt.Probability.CStarProbabilitySpace
