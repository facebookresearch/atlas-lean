/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.LovaszExtensionWanted

open Classical in
/-- **Lovász extension of a set function.** For a finite ground type `E` and any set function
`f : Finset E → ℝ` with `f ∅ = 0`, the Lovász extension is the function
`f̂ : (E → Set.Icc (0 : ℝ) 1) → ℝ` defined by
$$\hat f(x) = \int_0^1 f(\{e \in E : x_e \ge \lambda\})\,d\lambda.$$
The integral is with respect to Lebesgue measure, and the upper level sets include equality.

Sources: L. Lovász, "Submodular functions and convexity", in *Mathematical Programming:
The State of the Art*, Springer, 1983, pp. 235–257, §3,
https://doi.org/10.1007/978-3-642-68874-4_10; S. Fujishige, *Submodular Functions and
Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §6.3, pp. 176–180. -/
public def_wanted lovaszExtension (E : Type*) [Fintype E] (f : Finset E → ℝ)
    (h_empty : f ∅ = 0) :
    {g : (E → Set.Icc (0 : ℝ) 1) → ℝ //
      ∀ x, g x = ∫ t in (0 : ℝ)..1, f (Finset.univ.filter fun e => t ≤ (x e : ℝ))}

end MathlibExt.Combinatorics.LovaszExtensionWanted
