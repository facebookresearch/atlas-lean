/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.AMSJoinSize
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

namespace Cslib.Databases.JoinSizeEstimation

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open Classical in
/-- **Join-size estimation from shared-sign AMS sketches.** For bags on schemas
`X ∪ {a}` and `Y ∪ {a}`, with the non-key attributes disjoint, the join cardinality is
the inner product of the key frequencies. Joining the first bag with a copy whose
non-key attributes are renamed apart gives the second frequency moment.

On any probability space, the product of the two sketches using the same pairwise
independent signs is unbiased for the join cardinality. Each sign has the fair
two-point law, expressed as equally weighted Dirac masses at `-1` and `1`.
Almost-everywhere measurability supplies the measure-theoretic background condition.
The two-sign expectation is one on the diagonal and zero off the diagonal;
pairwise independence suffices. The schemas and bag supports are finite, but the
attribute and value types need not be finite, and empty bags are allowed.

Sources: N. Alon, P. B. Gibbons, Y. Matias and M. Szegedy,
*Tracking Join and Self-Join Sizes in Limited Storage*, JCSS 64(3) (2002),
Section 4.3, Lemma 4.4(1) and its proof; N. Alon, Y. Matias and M. Szegedy,
*The Space Complexity of Approximating the Frequency Moments*, JCSS 58 (1999),
Theorem 2.2 and its proof. -/
public theorem_wanted joinSizeEstimation {Attr D : Type*} (X Y : Finset Attr) (a : Attr)
    (hXY : Disjoint X Y) (haX : a ∉ X) (haY : a ∉ Y)
    (R : BagRelation D (X ∪ {a})) (S : BagRelation D (Y ∪ {a})) :
    let f := BagRelation.keyCounts (a := a) (by simp) R
    let g := BagRelation.keyCounts (a := a) (by simp) S
    BagRelation.totalMultiplicity (BagRelation.join R S) = f.sum (fun i n => n * g i) ∧
    (∀ (ρ : Equiv.Perm Attr) (hρ : ρ a = a) (hXρ : Disjoint X (X.map ρ.toEmbedding)),
      BagRelation.totalMultiplicity (BagRelation.join R (BagRelation.rename ρ R)) =
        f.sum (fun _ n => n ^ 2)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (s : D → Ω → ℝ)
        (hmeas : ∀ i, AEMeasurable (s i) μ)
        (hlaw : ∀ i, Measure.map (s i) μ =
          (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1)
        (hind : Pairwise (fun i j => IndepFun (s i) (s j) μ)),
      let zR := BagRelation.amsSketch (a := a) (by simp) R s
      let zS := BagRelation.amsSketch (a := a) (by simp) S s
      (∫ ω, zR ω * zS ω ∂μ) = (f.sum (fun i n => n * g i) : ℝ) ∧
      (∫ ω, zR ω * zS ω ∂μ) =
        (BagRelation.totalMultiplicity (BagRelation.join R S) : ℝ) ∧
      ∀ i j, (∫ ω, s i ω * s j ω ∂μ) = if i = j then 1 else 0)

end Cslib.Databases.JoinSizeEstimation

end
