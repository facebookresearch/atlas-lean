/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Analysis.Convex.Subdifferential

namespace WantedExt.Analysis.FermatRuleWanted

/-- **Fermat's rule for convex functions.** A convex function on a real normed space,
with values in `(-∞, +∞]` and finite at `x`, has a global minimum at `x` if and only if
the zero continuous real linear functional belongs to its convex subdifferential at `x`.
Convexity is expressed by the real-height epigraph; `hnotbot` excludes negative infinity
from the range, and `hfinite` excludes positive infinity at `x`.

Sources: R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §23;
H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in
Hilbert Spaces*, 2nd ed., Springer, 2017, Chapter 16. -/
theorem_wanted isMinOn_univ_iff_zero_mem_convexSubdifferential
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (x : E)
    (hnotbot : ∀ y, f y ≠ ⊥)
    (hconvex : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hfinite : f x ≠ ⊤) :
    IsMinOn f Set.univ x ↔
      (0 : E →L[ℝ] ℝ) ∈ MetaMathlibExt.convexSubdifferential f x

end WantedExt.Analysis.FermatRuleWanted
