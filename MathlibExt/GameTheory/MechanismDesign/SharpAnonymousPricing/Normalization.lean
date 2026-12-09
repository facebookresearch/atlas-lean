/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Obligations

@[expose] public section

/-! # `ObligationBeta` needs a normalization

`ObligationBeta` as stated in `Obligations.lean` is false: with no buyers and equal-revenue mass
`r₀ = 1/2`, the (unique) point is a capped lex-maximizer, its endpoint masses sum to `1/2 < 1`, and
anonymous revenue `p · (1/2)/(p + 1/2) < 1/2` never reaches `1` (`not_obligationBeta`). The same
happens with buyers when every buyer is null at the maximizer. The source normalizes
`sup AP = 1` by scaling values.

What normalization delivers (`saturated_null_mass`): if `1 ≤ AP(base, p₀)` at some price `p₀`
(the base instance is tight somewhere) and every buyer at the maximizer is saturated and null
(`cᵢ = dᵢ = rᵢ(aᵢ)`), then the equal-revenue mass at the maximizer is at least `1`, so with
feasibility it equals `1` and the `Σ = 1` route of Lemma 12
(`JQAux.inv_sqrt_three_lt_of_receipt_le_one`) applies. This uses the union bound
`AP(base, p) ≤ r₀ + Σ max rᵢ = r₀ + Σ rᵢ(aᵢ)`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQCompact (IsLexMax)

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

open MathlibExt.GameTheory.MechanismDesign.JQCompact (chopLaws ChopFeasible chopCapped)

/-- **Unnormalized `ObligationBeta` fails for `n = 0, r₀ = 1 / 2`.** For empty families `r : Fin
0 → ℝ → ℝ` and `a : Fin 0 → ℝ`, `¬ ObligationBeta r a (1 / 2)`. -/
theorem not_obligationBeta (r : Fin 0 → ℝ → ℝ) (a : Fin 0 → ℝ) :
    ¬ ObligationBeta r a (1 / 2) := by
  intro h
  set x : Fin 0 → ℝ × ℝ := fun i => i.elim0
  have hbox : InBox r a x := fun i => i.elim0
  have hap : ∀ p > 0, apCurve (famCurves r a (1 / 2) x) p < 1 / 2 := by
    intro p hp
    have hs : sellQuantile
        (fun q : ℝ => (1 / 2 + ∑ i ∈ (∅ : Finset (Fin 0)), (x i).2) * (1 - q)) p =
        (1 / 2) / (p + 1 / 2) := by
      simp only [Finset.sum_empty, add_zero]
      exact sellQuantile_equalRevenue (by norm_num) hp
    unfold apCurve famCurves
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [hs]
    rw [show p * (1 - (1 - 1 / 2 / (p + 1 / 2))) = (1 / 2) * (p / (p + 1 / 2)) by ring]
    have : p / (p + 1 / 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hfeas : ChopFeasible r a (1 / 2) x := by
    rw [chopFeasible_iff (fun i => i.elim0) (by norm_num) hbox]
    intro p hp; linarith [hap p (by linarith)]
  have hmem : x ∈ chopCapped r a (1 / 2) := ⟨⟨fun i => i.elim0, hfeas⟩, fun i => i.elim0⟩
  have hmax : IsLexMax r a (1 / 2) x :=
    ⟨hmem, fun y _ => Or.inr ⟨by simp, by simp⟩⟩
  have hsum : ∑ j, famCurves r a (1 / 2) x j 0 < 1 := by
    simp [famCurves]; norm_num
  obtain ⟨β, hβ, hβ1, -⟩ := h x hmax hsum
  linarith [hap β (by linarith)]

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

/-- **Saturated buyers are fully chopped at the capped maximizer.** Given `Lemma2Shape (r i) (a
i)`, `r₀ ≥ 0`, `IsLexMax r a r₀ x`, and `(x k).1 = r k (a k)`, we have `(x k).2 = (x k).1`. -/
theorem maximizer_saturated_null (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) {k : Fin n} (hsat : (x k).1 = r k (a k)) :
    (x k).2 = (x k).1 := by
  have hbox := inBox_of_mem hmax.1
  rcases lt_or_eq_of_le (hbox k).2.2.1 with hd | hd
  · exfalso
    obtain ⟨u, hu, hlt⟩ := maximizer_lemma6 h2 hr₀ hmax hd
    have hg := shape_of_inBox h2 hbox k
    set g := hullChop (r k) (a k) (x k).1 (x k).2 with hgdef
    have hflat : ∀ q ∈ Icc (0 : ℝ) (a k), g q = r k (a k) - (x k).2 := fun q hq => by
      simp only [hgdef]; rw [hsat]; exact raiseChop_saturated (h2 k) (by linarith) hq
    have hle : g u ≤ g 0 := by
      have hg0' := hflat 0 ⟨le_rfl, (h2 k).pos.le⟩
      rcases le_total u (a k) with hua | hua
      · rw [hflat u ⟨hu.1.le, hua⟩, hg0']
      · rw [hg0', ← hflat (a k) ⟨(h2 k).pos.le, le_rfl⟩]
        exact hg.le_peak ⟨hu.1.le, hu.2⟩
    have hb : 0 ≤ r₀ + ∑ i, (x i).2 := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
    have : (g u - g 0) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.1.le
    linarith
  · exact hd

/-- **An all-saturated maximizer of a tight base instance has equal-revenue mass at least one.**
Given `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, `IsLexMax r a r₀ x`, `(x i).1 = r i (a i)` for all
`i`, and `p₀ > 0` with `1 ≤ apCurve (Fin.cons (fun q => r₀ * (1 - q)) r) p₀`, we have `1 ≤ r₀ +
∑ i, (x i).2`. -/
theorem saturated_null_mass (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) (hsat : ∀ i, (x i).1 = r i (a i)) {p₀ : ℝ}
    (hp₀ : 0 < p₀)
    (htight : 1 ≤ apCurve (Fin.cons (fun q => r₀ * (1 - q)) r : Fin (n + 1) → ℝ → ℝ) p₀) :
    1 ≤ r₀ + ∑ i, (x i).2 := by
  set B : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun q => r₀ * (1 - q)) r
  have hBc : ∀ j, ContinuousOn (B j) (Icc 0 1) := fun j =>
    Fin.cases (by simp only [B, Fin.cons_zero]; fun_prop) (fun i => (h2 i).cont) j
  have hB0 : ∀ j, 0 ≤ B j 0 := fun j =>
    Fin.cases (by simp [B, hr₀]) (fun i => (h2 i).zero_nonneg) j
  have hpeak : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1,
      B j q ≤ (Fin.cons r₀ (fun i => r i (a i)) : Fin (n + 1) → ℝ) j :=
    fun j => Fin.cases (fun q hq => by
      simp only [B, Fin.cons_zero]; nlinarith [hq.1, hq.2]) (fun i q hq => by
      simp only [B, Fin.cons_succ]; exact (h2 i).le_peak hq) j
  have hsum := apCurve_le_sum B hBc hB0 hp₀.le
  have hterm : ∀ j,
      p₀ * sellQuantile (B j) p₀ ≤ (Fin.cons r₀ (fun i => r i (a i)) : Fin (n + 1) → ℝ) j :=
    fun j => by
      have hs := sellQuantile_mem (hBc j) (hB0 j) p₀
      exact hs.2.trans (hpeak j _ hs.1)
  have htot : ∑ j, p₀ * sellQuantile (B j) p₀ ≤ r₀ + ∑ i, r i (a i) := by
    calc ∑ j, p₀ * sellQuantile (B j) p₀
        ≤ ∑ j, (Fin.cons r₀ (fun i => r i (a i)) : Fin (n + 1) → ℝ) j :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = r₀ + ∑ i, r i (a i) := by rw [Fin.sum_univ_succ]; rfl
  have hnull : ∀ i, (x i).2 = r i (a i) := fun i => by
    rw [maximizer_saturated_null h2 hr₀ hmax (hsat i), hsat i]
  simp only [hnull]
  linarith

/-- `ObligationBetaNormalized r a r₀` asserts that whenever `1 ≤ apCurve (Fin.cons (fun q => r₀
* (1 - q)) r) p₀` for some `p₀ > 0`, every `x` with `IsLexMax r a r₀ x` and `∑ j, famCurves r a
r₀ x j 0 < 1` admits `β > 1` with `apCurve (famCurves r a r₀ x) β = 1` and `apCurve (famCurves r
a r₀ x) p < 1` for all `p > β`. -/
def ObligationBetaNormalized (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ) : Prop :=
  (∃ p₀ > 0, 1 ≤ apCurve (Fin.cons (fun q => r₀ * (1 - q)) r : Fin (n + 1) → ℝ → ℝ) p₀) →
  ∀ x, IsLexMax r a r₀ x → ∑ j, famCurves r a r₀ x j 0 < 1 →
    ∃ β > 1, apCurve (famCurves r a r₀ x) β = 1 ∧ ∀ p > β, apCurve (famCurves r a r₀ x) p < 1

/-- Given `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, `IsLexMax r a r₀ x`, `p₀ > 0` with `1 ≤ apCurve
(Fin.cons (fun q => r₀ * (1 - q)) r) p₀`, and `r₀ + ∑ i, (x i).2 < 1`, there exists `k : Fin n`
with `(x k).1 < r k (a k)`. -/
theorem exists_unsaturated (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (htight : 1 ≤ apCurve (Fin.cons (fun q => r₀ * (1 - q)) r : Fin (n + 1) → ℝ → ℝ) p₀)
    (hlt : r₀ + ∑ i, (x i).2 < 1) : ∃ k, (x k).1 < r k (a k) := by
  by_contra hno
  push Not at hno
  have hbox := inBox_of_mem hmax.1
  have hsat : ∀ i, (x i).1 = r i (a i) := fun i => le_antisymm (hbox i).2.2.2 (hno i)
  linarith [saturated_null_mass h2 hr₀ hmax hsat hp₀ htight]

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
