/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.TotalVariationDistance

import MathlibExt.InformationTheory.MeasurePinsker

/-!
# KL tensorization and product Pinsker bounds

For two families of PMFs indexed by a finite type, on finite alphabets with measurable singletons,
assume that each first support is contained in the corresponding second support. The product KL
in nats is the sum of the coordinate divergences, and the statistical distance is at most the
square root of half that sum. For repeated laws on a single such alphabet, the sum is `n` times
the single-coordinate divergence. Zero-mass atoms contribute zero, including shared zeros, and
the empty product is a point mass with zero divergence and zero statistical distance.

## References

* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience, 2006, §2.5, Theorem 2.5.3 and equation (2.67) (relative entropy chain rule).
  Here we take its product case and use natural rather than base-two logarithms.
* Alexandre B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009,
  §2.3, Lemma 2.5 (Pinsker's inequality in total variation).
* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, Cambridge
  University Press, 2025, Theorem 7.10 (square-root form of Pinsker's inequality).
-/

open MeasureTheory
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker (totalVariationDist_le_sqrt_klDiv)
open scoped ENNReal

namespace InformationTheory

private theorem klDiv_pi_aux {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Finite (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p q : ∀ i, PMF (X i)) (h : ∀ i, (p i).support ⊆ (q i).support) :
    let P := Measure.pi (fun i ↦ (p i).toMeasure)
    let Q := Measure.pi (fun i ↦ (q i).toMeasure)
    (klDiv P Q).toReal = ∑ i, (klDiv (p i).toMeasure (q i).toMeasure).toReal ∧
      totalVariationDist P Q ≤
        Real.sqrt ((∑ i, (klDiv (p i).toMeasure (q i).toMeasure).toReal) / 2) := by
  classical
  let (i : ι) := Fintype.ofFinite (X i)
  let P := Measure.pi (fun i ↦ (p i).toMeasure)
  let Q := Measure.pi (fun i ↦ (q i).toMeasure)
  have hq0 (i : ι) (a : X i) (ha : q i a = 0) : p i a = 0 :=
    by_contra fun hp ↦ (PMF.mem_support_iff _ _).mp (h i ((PMF.mem_support_iff _ _).mpr hp)) ha
  have hmass (r : ∀ i, PMF (X i)) (x : ∀ i, X i) :
      Measure.pi (fun i ↦ (r i).toMeasure) {x} = ∏ i, r i (x i) := by
    rw [Measure.pi_singleton]
    exact Finset.prod_congr rfl fun i _ ↦
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  have hPQ : P ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    have hnull (ρ : Measure (∀ i, X i)) : ρ s = 0 ↔ ∀ x ∈ s, ρ {x} = 0 := by
      simpa only [Set.preimage_id] using
        (measure_preimage_eq_zero_iff_of_countable (μ := ρ) (f := id) (Set.to_countable s))
    rw [hnull Q] at hs
    rw [hnull P]
    intro x hx
    have hx0 := hs x hx
    change Measure.pi (fun i ↦ (q i).toMeasure) {x} = 0 at hx0
    rw [hmass, Finset.prod_eq_zero_iff] at hx0
    obtain ⟨i, hi, hz⟩ := hx0
    exact (hmass p x).trans (Finset.prod_eq_zero hi (hq0 i (x i) hz))
  let f (i : ι) (a : X i) : ℝ := Real.log ((p i a).toReal / (q i a).toReal)
  have hlog (x : ∀ i, X i) :
      P.real {x} * Real.log (P.real {x} / Q.real {x}) = P.real {x} * ∑ i, f i (x i) := by
    by_cases hx : P {x} = 0
    · simp [measureReal_def, hx]
    have hp (i : ι) (hi : i ∈ Finset.univ) : p i (x i) ≠ 0 :=
      fun h0 ↦ hx ((hmass p x).trans (Finset.prod_eq_zero hi h0))
    have hreal (r : ∀ i, PMF (X i)) :
        (Measure.pi fun i ↦ (r i).toMeasure).real {x} = ∏ i, (r i (x i)).toReal := by
      rw [measureReal_def, hmass, ENNReal.toReal_prod]
    congr 1
    rw [hreal p, hreal q, ← Finset.prod_div_distrib, Real.log_prod]
    intro i hi
    exact div_ne_zero (ENNReal.toReal_pos (hp i hi) ((p i).apply_ne_top _)).ne'
      (ENNReal.toReal_pos (mt (hq0 i (x i)) (hp i hi)) ((q i).apply_ne_top _)).ne'
  have hkl : (klDiv P Q).toReal = ∑ i, (klDiv (p i).toMeasure (q i).toMeasure).toReal := calc
    _ = ∑ x, P.real {x} * Real.log (P.real {x} / Q.real {x}) :=
      toReal_klDiv_eq_sum hPQ (by simp)
    _ = ∫ x, ∑ i, f i (x i) ∂P := by
      rw [integral_fintype Integrable.of_finite]
      simp only [hlog, smul_eq_mul]
    _ = ∑ i, ∫ x, f i (x i) ∂P := integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he := measurePreserving_eval (fun j ↦ (p j).toMeasure) i
      rw [← integral_map he.measurable.aemeasurable (by exact .of_discrete), he.map_eq,
        integral_fintype Integrable.of_finite, toReal_klDiv_toMeasure (hq0 i)]
      simp only [toMeasure_real_singleton, smul_eq_mul, f]
  exact ⟨hkl, hkl ▸ totalVariationDist_le_sqrt_klDiv (klDiv_ne_top hPQ Integrable.of_finite)⟩

universe u v

/-- **Tensorization of KL divergence and product Pinsker bounds.** Let `ι` be finite and let `pᵢ`
and `qᵢ` be PMFs on finite alphabets `X i` with measurable singletons. If `supp pᵢ ⊆ supp qᵢ`
for every `i`, then `D(⨂ᵢ pᵢ ‖ ⨂ᵢ qᵢ) = ∑ᵢ D(pᵢ ‖ qᵢ)` and the statistical distance between
the product laws is at most `√((∑ᵢ D(pᵢ ‖ qᵢ)) / 2)`. In particular, for PMFs `p, q` on one
finite alphabet with measurable singletons and `supp p ⊆ supp q`, the `n`-fold product laws
have divergence `n * D(p ‖ q)` and statistical distance at most `√(n * D(p ‖ q) / 2)`.

The divergence is finite and in nats. Terms with zero first mass are zero, including at shared
zeros. Statistical distance is the supremum of absolute differences of event probabilities
(half the `L1` distance on a finite alphabet). For empty `ι` or `n = 0`, both products are the
point mass on the empty tuple, and both the divergence and distance are zero.

Sources: Cover and Thomas, *Elements of Information Theory*, 2nd ed., Theorem 2.5.3, eq. (2.67)
(product case in nats); Tsybakov, *Introduction to Nonparametric Estimation*, §2.3, Lemma 2.5,
and Polyanskiy and Wu, *Information Theory: From Coding to Learning*, Theorem 7.10 (Pinsker). -/
public theorem klDiv_pi_eq_sum_and_tv_le :
    (∀ {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, Finite (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
      (p q : ∀ i, PMF (X i)), (∀ i, (p i).support ⊆ (q i).support) →
      let P := Measure.pi (fun i ↦ (p i).toMeasure)
      let Q := Measure.pi (fun i ↦ (q i).toMeasure)
      let D := ∑ i, (klDiv (p i).toMeasure (q i).toMeasure).toReal
      (klDiv P Q).toReal = D ∧ totalVariationDist P Q ≤ Real.sqrt (D / 2)) ∧
    (∀ {α : Type v} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
      (n : ℕ) (p q : PMF α), p.support ⊆ q.support →
      let P := Measure.pi (fun _ : Fin n ↦ p.toMeasure)
      let Q := Measure.pi (fun _ : Fin n ↦ q.toMeasure)
      let D := (n : ℝ) * (klDiv p.toMeasure q.toMeasure).toReal
      (klDiv P Q).toReal = D ∧ totalVariationDist P Q ≤ Real.sqrt (D / 2)) := by
  refine ⟨fun p q h ↦ klDiv_pi_aux p q h, fun n p q h ↦ ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    klDiv_pi_aux (fun _ : Fin n ↦ p) (fun _ : Fin n ↦ q) (fun _ ↦ h)

end InformationTheory
