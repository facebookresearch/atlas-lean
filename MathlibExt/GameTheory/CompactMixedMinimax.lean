/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sion
import Mathlib.Tactic

/-!
# Mixed minimax for continuous games on the unit square

Both players choose Borel probability laws on $[0,1]$. The row player maximizes the expected
gain and the column player minimizes it.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§2.7, Theorem 2.7.1 and (2.18), p. 48, equate the attained maximin and minimax of the double
integral of a continuous gain for laws on $[0,1]$. The explicit saddle witnesses and best replies
against each fixed law are established here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CompactMixedMinimax

open MeasureTheory Set
open scoped unitInterval ENNReal

/-- **Expected gain under independent mixed strategies.** For a continuous gain $A$ on the
unit square, a row law $F$ and a column law $G$, the row player receives
$\int_{[0,1]}\int_{[0,1]} A(x,y)\,dF(x)\,dG(y)$ in expectation.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §2.7, equation (2.18), p. 48. -/
noncomputable def expectedGain (A : C(I × I, ℝ)) (F G : ProbabilityMeasure I) : ℝ :=
  ∫ y, ∫ x, A (x, y) ∂(F : Measure I) ∂(G : Measure I)

private abbrev Law := ProbabilityMeasure I
private abbrev Moments := C(I, ℝ) → ℝ

private noncomputable def moments (F : Law) (g : C(I, ℝ)) := ∫ x, g x ∂(F : Measure I)

private theorem convex_moments : Convex ℝ (range moments) := by
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ a b ha hb hab
  let M := ENNReal.ofReal a • (F : Measure I) + ENNReal.ofReal b • (G : Measure I)
  have hM : IsProbabilityMeasure M := by
    constructor
    simp [M, ← ENNReal.ofReal_add ha hb, hab]
  refine ⟨⟨M, hM⟩, ?_⟩
  funext g
  change ∫ x, g x ∂M = a * moments F g + b * moments G g
  have hF : Integrable g (F : Measure I) :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hG : Integrable g (G : Measure I) :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add_measure (hF.smul_measure ENNReal.ofReal_ne_top)
    (hG.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

private def transposeGain (A : C(I × I, ℝ)) : C(I × I, ℝ) := ⟨fun z => A z.swap,
  A.continuous.comp continuous_swap⟩

private noncomputable def columnPayoff (A : C(I × I, ℝ)) (F : Law) : C(I, ℝ) where
  toFun y := ∫ x, A (x, y) ∂(F : Measure I)
  continuous_toFun := continuousOn_univ.mp <| continuousOn_integral_of_compact_support
    (k := univ) isCompact_univ (A.continuous.comp continuous_swap).continuousOn
    (fun _ _ _ hx => (hx (mem_univ _)).elim)

private theorem transpose_integral (A : C(I × I, ℝ)) (F G : Law) :
    moments G (columnPayoff A F) = moments F (columnPayoff (transposeGain A) G) :=
  integral_integral_swap_of_hasCompactSupport (f := fun y x : I => A (x, y))
    (A.continuous.comp continuous_swap) (.of_compactSpace _)

private theorem exists_mixed_saddle (A : C(I × I, ℝ)) : ∃ F G : Law,
    (∀ F', expectedGain A F' G ≤ expectedGain A F G) ∧
    ∀ G', expectedGain A F G ≤ expectedGain A F G' := by
  classical
  have : Nonempty Law := ⟨(Measure.dirac (0 : I)).toProbabilityMeasure⟩
  -- Each law is represented by the integrals of all continuous tests. A fixed test is a
  -- continuous linear coordinate in the ambient product space.
  let S := range moments
  have hcompact : IsCompact S := isCompact_range (continuous_pi fun g =>
    ProbabilityMeasure.continuous_integral_continuousMap g)
  -- Outside the moment range the choice of representative is immaterial. On the range,
  -- Fubini identifies the other section of the payoff with a coordinate evaluation as well.
  let rep := Function.invFun moments
  have hrep {p : Moments} (hp : p ∈ S) : moments (rep p) = p := Function.invFun_eq hp
  let K (q p : Moments) := q (columnPayoff A (rep p))
  have hcol (G : Law) {p : Moments} (hp : p ∈ S) :
      K (moments G) p = p (columnPayoff (transposeGain A) G) :=
    (transpose_integral A (rep p) G).trans (congrFun (hrep hp) _)
  have heval (F G : Law) : K (moments G) (moments F) = expectedGain A F G :=
    (hcol G (mem_range_self F)).trans (transpose_integral A F G).symm
  obtain ⟨_, ⟨G, rfl⟩, _, ⟨F, rfl⟩, h⟩ := Sion.exists_isSaddlePointOn (f := K)
    (range_nonempty moments) convex_moments hcompact
    (fun p _ => (continuous_apply (columnPayoff A (rep p))).continuousOn.lowerSemicontinuousOn)
    (fun p _ => ((LinearMap.proj (R := ℝ) (φ := fun _ : C(I, ℝ) => ℝ)
      (columnPayoff A (rep p))).convexOn convex_moments).quasiconvexOn)
    convex_moments (range_nonempty moments) hcompact
    (by rintro _ ⟨G, rfl⟩; exact ((continuous_apply _).continuousOn.congr
          (fun p hp => hcol G hp)).upperSemicontinuousOn)
    (by rintro _ ⟨G, rfl⟩; exact (((LinearMap.proj (R := ℝ) (φ := fun _ : C(I, ℝ) => ℝ)
          (columnPayoff (transposeGain A) G)).concaveOn convex_moments).congr
          (fun p hp => (hcol G hp).symm)).quasiconcaveOn)
  refine ⟨F, G, fun F' => ?_, fun G' => ?_⟩
  · simpa only [heval] using h _ (mem_range_self G) _ (mem_range_self F')
  · simpa only [heval] using h _ (mem_range_self G') _ (mem_range_self F)

/-- **Mixed minimax on the unit interval.** For a continuous zero-sum gain $A$ on $[0,1]^2$,
there are Borel probability laws $F$ and $G$ forming a saddle point: no row deviation raises
the expected gain and no column deviation lowers it. Their expected gain equals both the
supremum of the guaranteed row gains and the infimum of the gains conceded by the column player.
Against every fixed law, the other player's inner minimum or maximum is attained.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§2.7, Theorem 2.7.1 and (2.18), p. 48. For continuous gain on the unit square the book equates the
mixed maximin and minimax and explains attainment by compactness. The paired saddle inequalities,
their identification with the sup/inf expressions, and best-reply witnesses for each fixed law are
proved here in that setting. -/
theorem exists_mixed_minimax (A : C(I × I, ℝ)) : ∃ F G : ProbabilityMeasure I,
    (∀ F', expectedGain A F' G ≤ expectedGain A F G) ∧
    (∀ G', expectedGain A F G ≤ expectedGain A F G') ∧
    (⨆ F', ⨅ G', expectedGain A F' G') = expectedGain A F G ∧
    (⨅ G', ⨆ F', expectedGain A F' G') = expectedGain A F G ∧
    (∀ P, ∃ Q, ∀ Q', expectedGain A P Q ≤ expectedGain A P Q') ∧
    (∀ Q, ∃ P, ∀ P', expectedGain A P' Q ≤ expectedGain A P Q) := by
  obtain ⟨F, G, hrow, hcol⟩ := exists_mixed_saddle A
  have : Nonempty Law := ⟨F⟩
  have hright (P : Law) : Continuous (expectedGain A P) :=
    ProbabilityMeasure.continuous_integral_continuousMap (columnPayoff A P)
  have hleft (Q : Law) : Continuous (fun P => expectedGain A P Q) :=
    (ProbabilityMeasure.continuous_integral_continuousMap
      (columnPayoff (transposeGain A) Q)).congr fun P => (transpose_integral A P Q).symm
  have h₁ (P : Law) : (⨅ Q, expectedGain A P Q) ≤ expectedGain A F G :=
    ciInf_le_of_le (isCompact_range (hright P)).bddBelow G (hrow P)
  have h₂ (Q : Law) : expectedGain A F G ≤ ⨆ P, expectedGain A P Q :=
    le_ciSup_of_le (isCompact_range (hleft Q)).bddAbove F (hcol Q)
  refine ⟨F, G, hrow, hcol,
    le_antisymm (ciSup_le h₁) (le_ciSup_of_le ⟨_, forall_mem_range.mpr h₁⟩ F (le_ciInf hcol)),
    le_antisymm (ciInf_le_of_le ⟨_, forall_mem_range.mpr h₂⟩ G (ciSup_le hrow)) (le_ciInf h₂),
    fun P => ?_, fun Q => ?_⟩
  · obtain ⟨Q, _, hQ⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hright P).continuousOn
    exact ⟨Q, isMinOn_univ_iff.mp hQ⟩
  · obtain ⟨P, _, hP⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hleft Q).continuousOn
    exact ⟨P, isMaxOn_univ_iff.mp hP⟩

end MathlibExt.GameTheory.CompactMixedMinimax
