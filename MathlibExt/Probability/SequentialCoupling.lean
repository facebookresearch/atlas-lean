/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ApproximateCoupling
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.InformationTheory.DobrushinContraction

/-! # Composing discrete couplings -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)
open MathlibExt.InformationTheory.DobrushinContraction

namespace MathlibExt.Probability.TotalVariationCoupling

private lemma exists_joint {β : Type*} (p q : PMF β) :
    ∃ r : PMF (β × β), r.map Prod.fst = p ∧ r.map Prod.snd = q := by
  refine ⟨p.bind (fun x ↦ q.map (Prod.mk x)), ?_, ?_⟩
  · rw [PMF.map_bind]; simp only [PMF.map_comp]
    change p.bind (fun x ↦ q.map (Function.const _ x)) = p
    simp only [PMF.map_const, PMF.bind_pure]
  · rw [PMF.map_bind]; simp only [PMF.map_comp]
    change p.bind (fun _ ↦ q.map id) = q
    simp only [PMF.map_id, PMF.bind_const]

private lemma bind_coupled {α β : Type*} {p q : PMF α} {ε η : ℝ≥0∞}
    (h : CoupledWithin p q ε) (f g : α → PMF β)
    (hrow : ∀ a ∈ q.support, CoupledWithin (f a) (g a) η) :
    CoupledWithin (p.bind f) (q.bind g) (ε + η) := by
  classical
  obtain ⟨r, hr₁, hr₂, hr⟩ := coupledWithin_iff.mp h
  let D : Set (β × β) := {b | b.1 ≠ b.2}
  let A : Set (α × α) := {a | a.1 ≠ a.2}
  have hex (z : α × α) : ∃ w : PMF (β × β), w.map Prod.fst = f z.1 ∧ w.map Prod.snd = g z.2 ∧
      (z.1 = z.2 → z.2 ∈ q.support → w.toOuterMeasure D ≤ η) := by
    obtain ⟨a, b⟩ := z
    by_cases hab : a = b ∧ b ∈ q.support
    · obtain ⟨rfl, hb⟩ := hab
      obtain ⟨w, hf, hg, hw⟩ := coupledWithin_iff.mp (hrow _ hb)
      exact ⟨w, hf, hg, fun _ _ ↦ hw⟩
    · obtain ⟨w, hf, hg⟩ := exists_joint (f a) (g b)
      exact ⟨w, hf, hg, fun e m ↦ (hab ⟨e, m⟩).elim⟩
  choose w hw₁ hw₂ hwD using hex
  refine coupledWithin_iff.mpr ⟨r.bind w, ?_, ?_, ?_⟩
  · rw [PMF.map_bind, ← hr₁, PMF.bind_map]; simp only [hw₁, Function.comp_def]
  · rw [PMF.map_bind, ← hr₂, PMF.bind_map]; simp only [hw₂, Function.comp_def]
  · change (r.bind w).toOuterMeasure D ≤ ε + η
    rw [PMF.toOuterMeasure_bind_apply]
    calc
      _ ≤ ∑' z, (A.indicator (⇑r) z + r z * η) := by
        apply tsum_le_tsum; intro z
        change r z * (w z).toOuterMeasure D ≤ A.indicator (⇑r) z + r z * η
        by_cases hz : z ∈ A
        · rw [indicator_of_mem hz]
          have hle : (w z).toOuterMeasure D ≤ 1 := by
            rw [← ((w z).toOuterMeasure_apply_eq_one_iff univ).mpr (subset_univ _)]
            exact measure_mono (subset_univ D)
          exact (mul_le_of_le_one_right' hle).trans (le_add_right le_rfl)
        · rw [indicator_of_notMem hz, zero_add]
          by_cases hrz : r z = 0
          · simp [hrz]
          · have hmem : z.2 ∈ q.support := by
              rw [← hr₂, PMF.mem_support_map_iff]
              exact ⟨z, (r.mem_support_iff _).mpr hrz, rfl⟩
            exact mul_le_mul_right (hwD z (not_not.mp hz) hmem) _
      _ = r.toOuterMeasure A + η := by
        rw [tsum_add, ENNReal.tsum_mul_right, r.tsum_coe, one_mul, r.toOuterMeasure_apply]
      _ ≤ _ := add_le_add hr le_rfl

private lemma bind_contraction {α β : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    (p q : PMF α) (K : α → PMF β) :
    totalVariationDist (p.bind K).toMeasure (q.bind K).toMeasure ≤
      (⨆ a, ⨆ b, totalVariationDist (K a).toMeasure (K b).toMeasure) *
        totalVariationDist p.toMeasure q.toMeasure := by
  let κ : Kernel α β := Kernel.ofFunOfCountable fun a ↦ (K a).toMeasure
  have : IsMarkovKernel κ := ⟨fun a ↦ PMF.toMeasure.isProbabilityMeasure (K a)⟩
  have hbind (v : PMF α) : (v.bind K).toMeasure = κ ∘ₘ v.toMeasure := by
    ext s hs
    rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hs]
    congr 1; funext a
    rw [smul_apply, v.toMeasure_apply_singleton _ (measurableSet_singleton a)]
    rfl
  have hκ (a : α) : κ a = (K a).toMeasure := rfl
  simpa only [← hbind, dobrushinCoeff, hκ] using
    totalVariationDist_comp_le κ p.toMeasure q.toMeasure

/-- **Sequential composition and contraction of discrete couplings.** Suppose $p,q$ can be coupled
with disagreement at most $\varepsilon$. If $f(a),g(a)$ can be coupled within $\eta$ at each $a$
in the support of $q$, then $pf,qg$ can be coupled within $\varepsilon+\eta$. Combining a second
independent pair of laws coupled within $\eta$ by any common function also gives a coupling within
$\varepsilon+\eta$. On finite sets, a common kernel $K$ satisfies
$\delta(pK,qK)\le D\,\delta(p,q)$, where $D$ is the maximum statistical distance between its rows.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing
Times*, 2nd ed., [§4.2, Proposition 4.7, pp. 50–52](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=66)
and [§4.4, proof of Lemma 4.11, equations (4.26)–(4.28), p. 54](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=70).
The source applies the row-distance argument to powers of one transition matrix; the arbitrary
kernels and additive disagreement bounds are extensions. -/
theorem sequential_coupling_and_contraction {α β : Type*} (p q : PMF α) :
    (∀ {ε η} (f g : α → PMF β), CoupledWithin p q ε →
      (∀ a ∈ q.support, CoupledWithin (f a) (g a) η) →
      CoupledWithin (p.bind f) (q.bind g) (ε + η)) ∧
    (∀ {γ : Type*} {ε η} (r s : PMF β) (h : α → β → γ), CoupledWithin p q ε →
      CoupledWithin r s η →
      CoupledWithin (p.bind fun a ↦ r.map (h a)) (q.bind fun a ↦ s.map (h a)) (ε + η)) ∧
    (∀ [Finite α] [Finite β] (K : α → PMF β),
      letI : MeasurableSpace α := ⊤; letI : MeasurableSpace β := ⊤
      totalVariationDist (p.bind K).toMeasure (q.bind K).toMeasure ≤
        (⨆ a, ⨆ b, totalVariationDist (K a).toMeasure (K b).toMeasure) *
          totalVariationDist p.toMeasure q.toMeasure) := by
  refine ⟨fun f g hp ↦ bind_coupled hp f g, ?_, ?_⟩
  · intro γ ε η r s h hp hr
    exact bind_coupled hp _ _ (fun a _ ↦ hr.map (h a))
  · intro _ _ K
    let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace β := ⊤
    exact bind_contraction p q K

end MathlibExt.Probability.TotalVariationCoupling
