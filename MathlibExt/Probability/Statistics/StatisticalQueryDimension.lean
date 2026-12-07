/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# VSTAT and statistical dimension with average correlation

The VSTAT oracle is a relation on queries and replies. A comparison family contains distinct
probability measures dominated by a reference law, with square-integrable centered densities.
Statistical dimension takes a supremum over the admissible levels of finite witness families;
the witness predicate records actual admissibility even when the supremum is not attained.

Source: Feldman, Grigorescu, Reyzin, Vempala and Xiao, *Statistical Algorithms and a Lower Bound
for Detecting Planted Cliques*, <https://arxiv.org/abs/1201.1214v6>, Definition 2.3, §2.3,
Definitions 2.5 and 3.6. The supremum convention also appears in Feldman,
*A General Characterization of the Statistical Query Complexity*,
<https://arxiv.org/abs/1608.02198v2>, §6.2.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.StatisticalQueryDimension

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **VSTAT tolerance.** For sample-size parameter `t > 0` and query mean `p ∈ [0,1]`, the
allowed error is `max (1 / t) (√(p * (1 - p) / t))`.

Source: Feldman et al., arXiv:1201.1214v6, Definition 2.3. -/
noncomputable def vstatTolerance (t p : ℝ) : ℝ :=
  max (1 / t) (Real.sqrt (p * (1 - p) / t))

/-- **VSTAT reply relation.** On a probability law `D`, a query is a measurable real function
`h` valued in `[0,1]`. For `t > 0`, any real reply within the VSTAT tolerance of its expectation
is allowed. The reply is not clipped to `[0,1]`.

Source: Feldman et al., arXiv:1201.1214v6, Definition 2.3. -/
def VSTATReply (D : Measure Ω) (t : ℝ) (h : Ω → ℝ) (v : ℝ) : Prop :=
  IsProbabilityMeasure D ∧ 0 < t ∧ Measurable h ∧ (∀ x, h x ∈ Set.Icc (0 : ℝ) 1) ∧
    |v - (∫ x, h x ∂D)| ≤ vstatTolerance t (∫ x, h x ∂D)

/-- **Centered likelihood ratio.** The real projection of the Radon–Nikodym derivative of `Q`
with respect to `D`, minus one. The statistical dimension only uses this function for dominated
probability alternatives whose centered ratio is square-integrable.

Source: Feldman et al., arXiv:1201.1214v6, §2.3. -/
noncomputable def centeredDensity (D Q : Measure Ω) (x : Ω) : ℝ :=
  (Q.rnDeriv D x).toReal - 1

/-- An admissible alternative is a probability law dominated by `D` with finite centered
second moment under `D`. These hypotheses give an integrable product for any two alternatives. -/
def IsCorrelationAlternative (D Q : Measure Ω) : Prop :=
  IsProbabilityMeasure Q ∧ Q ≪ D ∧ MemLp (centeredDensity D Q) 2 D

/-- **Pairwise correlation.** For admissible alternatives `Q` and `R`, this is the signed
inner product of their centered likelihood ratios in `L²(D)`. Outside that domain the
raw expression uses the totalized Bochner integral and is not an admissibility test.

Source: Feldman et al., arXiv:1201.1214v6, §2.3 (p. 8). This helper is the inner product
inside the absolute value in the paper's pairwise correlation. -/
noncomputable def pairwiseCorrelation (D Q R : Measure Ω) : ℝ :=
  ∫ x, centeredDensity D Q x * centeredDensity D R x ∂D

/-- **Average correlation.** Average the absolute pairwise correlations over all ordered
pairs in the finite family `H`, including the diagonal. The formula is used only for
nonempty admissible subfamilies in the dimension predicate.

Source: Feldman et al., arXiv:1201.1214v6, §2.3 (p. 8). -/
noncomputable def averageCorrelation (D : Measure Ω) (H : Finset (Measure Ω)) : ℝ :=
  (∑ Q ∈ H, ∑ R ∈ H, |pairwiseCorrelation D Q R|) / (H.card : ℝ) ^ 2

/-- **Admissible average-correlation dimension level.** Fix `γ > 0`. At level `d > 0`, every
nonempty subfamily `G` of `H` with `|H| ≤ d * |G|` must have average correlation at most `γ`.
For finite positive `d` this is the source's threshold `|G| ≥ |H| / d`. The convention `d = ∞`
tests every nonempty subfamily. The finite family must itself be nonempty and all its members
must be admissible alternatives to the reference probability `D`. Neither `γ ≤ 0` nor `d = 0`
is allowed.

Source: Feldman et al., arXiv:1201.1214v6, Definition 2.5. -/
def IsAverageCorrelationLevel (D : Measure Ω) (H : Finset (Measure Ω)) (γ : ℝ)
    (d : ℝ≥0∞) : Prop :=
  IsProbabilityMeasure D ∧ 0 < γ ∧ 0 < d ∧ H.Nonempty ∧
    (∀ Q ∈ H, IsCorrelationAlternative D Q) ∧
    ∀ G ⊆ H, G.Nonempty → (H.card : ℝ≥0∞) ≤ d * (G.card : ℝ≥0∞) →
      averageCorrelation D G ≤ γ

/-- **Statistical dimension of a finite family.** The supremum of the admissible levels for
`γ > 0`, in `[0, ∞]`. If there is no admissible level (in particular if `γ ≤ 0`), the value is zero.
Even a finite positive supremum need not itself be admissible; use `IsAverageCorrelationLevel`
to test the boundary. If the levels are unbounded, the supremum is `∞`.

Source: Feldman et al., arXiv:1201.1214v6, Definition 2.5; the supremum interpretation
allows a boundary level to be unattained. -/
noncomputable def averageCorrelationDimension (D : Measure Ω) (H : Finset (Measure Ω))
    (γ : ℝ) : ℝ≥0∞ :=
  sSup {d | IsAverageCorrelationLevel D H γ d}

/-- **Finite witness for a decision dimension level.** Some nonempty finite subfamily of the
alternatives must satisfy `IsAverageCorrelationLevel` at the specified `γ > 0` and `d > 0`.
The rest of the alternative class is not tested. In particular, comparing `d` with the
numerical supremum is not a substitute for exhibiting a witness at `d`.

Source: Feldman et al., arXiv:1201.1214v6, Definition 3.6. -/
def HasDecisionDimensionWitness (D : Measure Ω) (alternatives : Set (Measure Ω))
    (γ : ℝ) (d : ℝ≥0∞) : Prop :=
  ∃ H : Finset (Measure Ω), (↑H : Set (Measure Ω)) ⊆ alternatives ∧
    IsAverageCorrelationLevel D H γ d

/-- **Statistical dimension of a decision problem.** To distinguish `D` from `alternatives`,
take the supremum in `[0, ∞]` of levels certified by some nonempty finite subfamily at `γ > 0`.
An empty class or nonpositive `γ` gives zero, and unbounded levels give `∞`. A finite or infinite
supremum need not itself be witnessed; use `HasDecisionDimensionWitness` to test a specific level.

Source: Feldman et al., arXiv:1201.1214v6, Definition 3.6, and the supremum formulation in
Feldman, arXiv:1608.02198v2, §6.2. -/
noncomputable def decisionCorrelationDimension (D : Measure Ω) (alternatives : Set (Measure Ω))
    (γ : ℝ) : ℝ≥0∞ :=
  sSup {d | HasDecisionDimensionWitness D alternatives γ d}

/-- Adding alternatives does not invalidate any existing finite witness. -/
theorem HasDecisionDimensionWitness.mono {D : Measure Ω} {A B : Set (Measure Ω)}
    {γ : ℝ} {d : ℝ≥0∞} (hw : HasDecisionDimensionWitness D A γ d) (hAB : A ⊆ B) :
    HasDecisionDimensionWitness D B γ d := by
  obtain ⟨H, hHA, hlevel⟩ := hw
  exact ⟨H, hHA.trans hAB, hlevel⟩

/-- Adding alternatives cannot decrease the decision dimension. -/
theorem decisionCorrelationDimension_mono (D : Measure Ω) {A B : Set (Measure Ω)}
    (hAB : A ⊆ B) (γ : ℝ) :
    decisionCorrelationDimension D A γ ≤ decisionCorrelationDimension D B γ := by
  unfold decisionCorrelationDimension
  apply sSup_le
  intro d hd
  have hA : HasDecisionDimensionWitness D A γ d := hd
  exact le_sSup (show d ∈ {r | HasDecisionDimensionWitness D B γ r} from hA.mono hAB)

end MathlibExt.Probability.Statistics.StatisticalQueryDimension
