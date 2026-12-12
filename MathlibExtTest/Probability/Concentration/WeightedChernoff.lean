/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.WeightedChernoff

open MeasureTheory ProbabilityTheory unitInterval MathlibExt.Probability.WeightedChernoff

/-- Unit weights recover the unweighted Chernoff bound for a sum of independent indicators,
with `C = 1`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {X : Fin m → Ω → ℝ} (hX : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hX01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i, 1 * X i ω - ∫ ω', ∑ i, 1 * X i ω' ∂P|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * 1 * (∫ ω, ∑ i, 1 * X i ω ∂P + t / 3)))) :=
  weighted_chernoff (fun _ => zero_le_one) (fun _ => le_rfl) ht hX hXm hX01

/-- A random half of the edges of the complete graph on four vertices: the number of kept
edges, out of six, concentrates around three. -/
example {t : ℝ} (ht : 0 ≤ t) :
    (setBer(((Finset.univ.filter fun e : Sym2 (Fin 4) => ¬ e.IsDiag : Finset _) : Set _),
        (⟨1 / 2, by norm_num, by norm_num⟩ : I))).real
      {s | t ≤ |∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin 4) => ¬ e.IsDiag),
          s.indicator (fun _ => (1 : ℝ)) e -
        ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) *
          ∑ _e ∈ Finset.univ.filter (fun e : Sym2 (Fin 4) => ¬ e.IsDiag), (1 : ℝ)|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * 1 * (((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) *
        ∑ _e ∈ Finset.univ.filter (fun e : Sym2 (Fin 4) => ¬ e.IsDiag), (1 : ℝ) + t / 3)))) :=
  weighted_chernoff_setBernoulli (fun _ _ => zero_le_one) (fun _ _ => le_rfl) ht
