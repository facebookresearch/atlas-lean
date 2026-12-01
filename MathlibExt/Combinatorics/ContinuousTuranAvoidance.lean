/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Open competitors for continuous Turán bounds

An open subset of the ambient square that avoids a planar pattern gives a lower bound on
`opx`. In particular, if two points of a pattern are separated horizontally by at least the
width of an open vertical strip, every subset of that strip avoids the pattern.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Section 1, p. 2 (planar containment and the supremum defining `opx`).
  <https://math.colgate.edu/~integers/y1/y1.pdf>
* The boundedness argument follows `MetaMathlibExt.opx_mono_left` in
  `MathlibExt.Combinatorics.ContinuousTuran`.
-/

namespace MetaMathlibExt.ContinuousTuran

open MeasureTheory Set

/-- **Area of an open avoiding competitor.** If an open set $S \subseteq [0,n]^2$ avoids the
planar pattern $P$, its area is at most $\operatorname{opx}(n,P)$. -/
public theorem volume_real_le_opx_of_avoids {n : ℝ} {S P : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n) (hfree : ¬ PointSetContainsPattern S P) :
    volume.real S ≤ opx n P := by
  refine le_csSup ?_ ⟨S, ⟨hS, hSn, hfree⟩, rfl⟩
  refine ⟨volume.real (Icc 0 n ×ˢ Icc 0 n), ?_⟩
  rintro _ ⟨T, ⟨_, hT, _⟩, rfl⟩
  exact measureReal_mono hT (isCompact_Icc.prod isCompact_Icc).measure_ne_top

/-- **A horizontal gap forbids containment in a narrow strip.** Suppose $P$ contains points
$p,q$ with $p_x < q_x$ and $b-a \le q_x-p_x$. If every point of $S$ has horizontal coordinate
in $(a,b)$, then $S$ does not contain $P$. -/
public theorem not_pointSetContainsPattern_of_fst_gap {S P : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    {a b : ℝ} (hp : p ∈ P) (hq : q ∈ P) (hpq : p.1 < q.1) (hgap : b - a ≤ q.1 - p.1)
    (hS : ∀ r ∈ S, r.1 ∈ Ioo a b) : ¬ PointSetContainsPattern S P := by
  rintro ⟨f, g, hf, _, hmem⟩
  have hleft := (hS _ (hmem p hp)).1
  have hright := (hS _ (hmem q hq)).2
  have hdist := hgap.trans (hf q hq p hp hpq)
  linarith

end MetaMathlibExt.ContinuousTuran
