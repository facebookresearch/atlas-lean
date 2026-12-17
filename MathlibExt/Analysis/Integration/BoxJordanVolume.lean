/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability

/-!
# Riemann integration over a bounded set with null boundary

A function bounded on the set is extended by zero before taking a tagged Riemann integral on
a containing box.
The original function need only be continuous on the set, not on its closure. A null boundary
makes the extension almost everywhere continuous, even when the set itself is not Borel.
-/

public section

open Set MeasureTheory

namespace BoxIntegral

variable {ι : Type*} [Fintype ι] {I J : Box ι} {s : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}

/-- **Zero extension from a Jordan measurable set.** Let $I=\prod_i(a_i,b_i]$ have finitely
many coordinates, with $a_i<b_i$. Suppose $s\subseteq\bar I$ has boundary of Lebesgue measure
zero and the real function $f$ is bounded and continuous on $s$. Its extension by zero off $s$
has tagged Riemann integral on $I$ equal to the Lebesgue integral of $f$ over $s$. Each tag lies
in its closed cell and the sums use Lebesgue volume weights, with a uniform mesh tending to zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Definition 10.5.4,
pp. 124–125, and Proposition 10.5.5, p. 125, with Proposition 10.5.1, p. 123. The source uses
Darboux integrability on possibly degenerate closed rectangles; the identification with the Lebesgue
integral of $f$ is derived here. -/
theorem hasIntegral_riemann_indicator_of_null_frontier (hsI : s ⊆ Box.Icc I)
    (hfr : volume (frontier s) = 0) (hf : ContinuousOn f s) (hb : ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C) :
    HasIntegral I IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume
      (∫ x in s, f x) := by
  obtain ⟨C, hC⟩ := hb
  have hb' : ∃ C' : ℝ, ∀ x ∈ Box.Icc I, ‖s.indicator f x‖ ≤ C' := by
    refine ⟨max 0 C, fun x _ => ?_⟩
    by_cases hx : x ∈ s
    · simpa [indicator_of_mem hx] using (hC x hx).trans (le_max_right 0 C)
    · simp [indicator_of_notMem hx]
  have hc : ∀ᵐ x ∂volume, ContinuousAt (s.indicator f) x := by
    filter_upwards [compl_mem_ae_iff.mpr hfr] with x hx using
      (hf.mono interior_subset).continuousAt_indicator hx
  have hi := AEContinuous.hasBoxIntegral volume hb' hc IntegrationParams.Riemann
  have hs : NullMeasurableSet s volume := nullMeasurableSet_of_null_frontier hfr
  have heq : (∫ x in I, s.indicator f x) = ∫ x in s, f x := by
    rw [setIntegral_congr_set I.coe_ae_eq_Icc,
      integral_indicator₀ (hs.mono Measure.restrict_le_self),
      Measure.restrict_restrict_of_subset hsI]
  rwa [← heq]

/-- **Jordan volume as Lebesgue outer measure.** Let $I=\prod_i(a_i,b_i]$ in a finite-coordinate
real space, where $a_i<b_i$. If $s\subseteq\bar I$ has boundary of Lebesgue measure zero, the
indicator taking the value one on $s$ and zero elsewhere has tagged Riemann integral on $I$
equal to the real-valued Lebesgue outer measure of $s$. Tags range over the closed cells, the
weights are Lebesgue volumes, and the mesh tends uniformly to zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.3, p. 124, with the boundary criterion of Proposition 10.5.1, p. 123.
The source defines Jordan volume by the Darboux integral on a possibly degenerate containing
rectangle and defines outer measure by open-rectangle covers. -/
theorem hasIntegral_riemann_indicator_one_volume (hsI : s ⊆ Box.Icc I)
    (hfr : volume (frontier s) = 0) :
    HasIntegral I IntegrationParams.Riemann (s.indicator fun _ => (1 : ℝ)) BoxAdditiveMap.volume
      (volume.real s) := by
  simpa using hasIntegral_riemann_indicator_of_null_frontier (f := fun _ => (1 : ℝ)) hsI hfr
    continuousOn_const ⟨1, by simp⟩

/-- **Independence of the containing box.** Let $I$ and $J$ be half-open rectangular boxes in
finitely many real coordinates, each with strictly positive side lengths. Suppose a set $s$ is
contained in both closed boxes and its boundary has Lebesgue measure zero. For $f$ real-valued,
bounded and continuous on $s$, the tagged Riemann integrals of its zero extension on $I$ and on $J$
are equal; this statement gives only the equality, and both integrals exist by
`hasIntegral_riemann_indicator_of_null_frontier`. Both integrals use closed-cell tags, Lebesgue
volume weights and uniformly vanishing mesh.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.1, p. 123, Definition 10.5.4 and the box-independence discussion, pp. 124–125, and
Proposition 10.5.5, p. 125. The source uses Darboux integrals over possibly degenerate
closed rectangles. -/
theorem integral_riemann_indicator_eq_of_null_frontier (hsI : s ⊆ Box.Icc I)
    (hsJ : s ⊆ Box.Icc J) (hfr : volume (frontier s) = 0) (hf : ContinuousOn f s)
    (hb : ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C) :
    integral I IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume =
      integral J IntegrationParams.Riemann (s.indicator f) BoxAdditiveMap.volume :=
  (hasIntegral_riemann_indicator_of_null_frontier hsI hfr hf hb).integral_eq.trans
    (hasIntegral_riemann_indicator_of_null_frontier hsJ hfr hf hb).integral_eq.symm

end BoxIntegral
