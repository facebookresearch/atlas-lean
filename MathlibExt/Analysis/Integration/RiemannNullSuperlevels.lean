/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion
import Mathlib.Analysis.BoxIntegral.Integrability

/-!
# Positive superlevel sets and tagged integral zero

A bounded nonnegative function on a box has tagged Riemann integral zero exactly when every
positive superlevel set in the closed box has null closure. Requiring just the superlevel sets
to be null would not suffice: a null set may be dense in the box.
-/

public section

open Set Filter MeasureTheory BoxIntegral
open scoped Topology

namespace RiemannNullSuperlevels

/-- **Continuity with value zero, detected by superlevel closures.**
Let $f$ be real-valued on a topological space, nonnegative on $S$, and let $x\in S$.
Then $f(x)=0$ and $f$ is continuous at $x$ relative to $S$ exactly when, for every $c>0$,
$x$ lies outside the closure of $\{y\in S:f(y)\ge c\}$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.13, p. 122, concerns nonnegative functions of integral zero. The pointwise criterion in
a general topological space is derived here. -/
theorem zero_continuous_iff {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ} {x : X}
    (hx : x ∈ S) (hn : ∀ y ∈ S, 0 ≤ f y) :
    (f x = 0 ∧ ContinuousWithinAt f S x) ↔ ∀ c > 0, x ∉ closure {y ∈ S | c ≤ f y} := by
  constructor
  · rintro ⟨h0, hc⟩ c hpos hcl
    have h := (hc.mono (show {y ∈ S | c ≤ f y} ⊆ S from fun _ h => h.1)).mem_closure_image hcl
    have hsub : f '' {y ∈ S | c ≤ f y} ⊆ Ici c := by rintro _ ⟨y, hy, rfl⟩; exact hy.2
    exact (not_le.mpr hpos) (h0 ▸ (closure_minimal hsub isClosed_Ici h : c ≤ f x))
  · intro h
    have h0 : f x = 0 := le_antisymm (le_of_not_gt fun hp => h _ hp (subset_closure ⟨hx, le_rfl⟩))
      (hn _ hx)
    refine ⟨h0, ?_⟩; rw [ContinuousWithinAt, h0, Metric.tendsto_nhds]
    intro ε hε
    have hu : ∀ᶠ y in 𝓝 x, y ∉ closure {t ∈ S | ε ≤ f t} :=
      isClosed_closure.isOpen_compl.mem_nhds (h ε hε)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyS
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn y hyS)]
    exact lt_of_not_ge fun he => hy (subset_closure ⟨hyS, he⟩)

variable {ι : Type*} [Fintype ι] {I : Box ι} {f : (ι → ℝ) → ℝ}

private theorem ae_regular (hi : BoxIntegral.Integrable I IntegrationParams.Riemann f
    BoxAdditiveMap.volume) : ∀ᵐ x ∂volume, x ∈ Box.Icc I → ContinuousWithinAt f (Box.Icc I) x := by
  simpa only [ae_iff, Classical.not_imp, mem_ofPred_eq] using
    volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hi

private theorem integrable_on_closed_box (hi : BoxIntegral.Integrable I IntegrationParams.Riemann f
    BoxAdditiveMap.volume) : IntegrableOn f (Box.Icc I) volume := by
  classical
  let S := Box.Icc I
  let N := toMeasurable volume {x ∈ S | ¬ContinuousWithinAt f S x}
  have hN : volume N = 0 := (measure_toMeasurable ..).trans
    (volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hi)
  have hc : ContinuousOn f (S \ N) := by
    intro x hx
    have H : ContinuousWithinAt f S x := by
      by_contra hh; exact hx.2 (subset_toMeasurable volume _ ⟨hx.1, hh⟩)
    exact H.mono sdiff_subset
  have hm : MeasurableSet (S \ N) := I.measurableSet_Icc.diff (measurableSet_toMeasurable ..)
  have hg := hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hm
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_integrable_riemann hi
  refine IntegrableOn.of_bound I.isCompact_Icc.measure_lt_top ?_ C ?_
  · apply hg.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem I.measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hN)] with x hx hnx
    exact piecewise_eq_of_mem _ _ _ ⟨hx, hnx⟩
  · filter_upwards [ae_restrict_mem I.measurableSet_Icc] with x hx using hC x hx

private theorem tagged_eq_lebesgue (hi : BoxIntegral.Integrable I IntegrationParams.Riemann f
    BoxAdditiveMap.volume) :
    BoxIntegral.integral I IntegrationParams.Riemann f BoxAdditiveMap.volume =
      ∫ x in Box.Icc I, f x := by
  have hf := (integrable_on_closed_box hi).mono_set Box.coe_subset_Icc
  rw [← setIntegral_congr_set I.coe_ae_eq_Icc]
  exact (hi.hasIntegral.mono (bot_le : ⊥ ≤ IntegrationParams.Riemann)).unique
    (hf.hasBoxIntegral ⊥ rfl)

/-- **Zero tagged integral is equivalent to null closures of all positive superlevel sets.**
Let $R$ be a finite-dimensional closed coordinate box with strictly positive side lengths,
and let $f$ be bounded and nonnegative on $R$. Its tagged Riemann integral exists and equals
zero if and only if the closure of $\{x\in R:f(x)\ge c\}$ has Lebesgue measure zero for every
$c>0$. The reverse implication does not assume integrability or measurability of $f$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.13, p. 122, asks for vanishing almost everywhere from nonnegativity and Riemann integral
zero. The characterization by superlevel closures is derived here. -/
theorem hasIntegral_zero_iff (hb : ∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C)
    (hn : ∀ x ∈ Box.Icc I, 0 ≤ f x) :
    HasIntegral I IntegrationParams.Riemann f BoxAdditiveMap.volume 0 ↔
      ∀ c > 0, volume (closure {x ∈ Box.Icc I | c ≤ f x}) = 0 := by
  let S := Box.Icc I
  have hS : IsClosed S := I.isCompact_Icc.isClosed
  constructor
  · intro hz c hc
    have H := hz.integrable
    have hI : (∫ x in S, f x) = 0 := (tagged_eq_lebesgue H).symm.trans hz.integral_eq
    have hnn : 0 ≤ᵐ[volume.restrict S] f :=
      (ae_restrict_mem I.measurableSet_Icc).mono (fun x hx => hn x hx)
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_on_closed_box H)).mp hI
    have h0' : ∀ᵐ x ∂volume, x ∈ S → f x = 0 := (ae_restrict_iff' hS.measurableSet).mp h0
    apply compl_mem_ae_iff.mp
    filter_upwards [h0', ae_regular H] with x hx hcont hcl
    have hxS := closure_minimal (show {y ∈ S | c ≤ f y} ⊆ S from fun _ h => h.1) hS hcl
    exact (zero_continuous_iff hxS hn).mp ⟨hx hxS, hcont hxS⟩ c hc hcl
  · intro h
    have hgood : ∀ᵐ x ∂volume, x ∈ S → f x = 0 ∧ ContinuousWithinAt f S x := by
      have H : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∉ closure {y ∈ S | 1 / (n + 1 : ℝ) ≤ f y} :=
        ae_all_iff.mpr fun n => compl_mem_ae_iff.mpr (h _ (by positivity))
      filter_upwards [H] with x hx hxS
      apply (zero_continuous_iff hxS hn).mpr; intro c hc
      obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hc
      have sub : {y ∈ S | c ≤ f y} ⊆ {y ∈ S | 1 / (n + 1 : ℝ) ≤ f y} :=
        fun _ hy => ⟨hy.1, hn'.le.trans hy.2⟩
      exact fun hcl => hx n (closure_mono sub hcl)
    have H : BoxIntegral.Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume := by
      apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero hb).mpr
      apply compl_mem_ae_iff.mp; filter_upwards [hgood] with x hx hbad
      exact hbad.2 (hx hbad.1).2
    have he : f =ᵐ[volume.restrict S] 0 := (ae_restrict_iff' hS.measurableSet).mpr
      (hgood.mono fun x hx hxS => (hx hxS).1)
    rw [← (show BoxIntegral.integral I IntegrationParams.Riemann f BoxAdditiveMap.volume = 0 by
      rw [tagged_eq_lebesgue H, integral_congr_ae he]; simp)]
    exact H.hasIntegral

/-- **A null exceptional set given by increasing closed sets.**
Let a nonnegative function on a finite-dimensional closed box $R$ with positive side lengths
have tagged Riemann integral zero. For $n\ge0$ let $F_n$ be the closure of the set in $R$
where $f\ge 1/(n+1)$. The $F_n$ increase, lie in $R$, and have null union. A point of $R$
lies outside this union exactly when $f$ is continuous there relative to $R$ and equals zero.

Source: existence of a null exceptional set outside which the function vanishes is posed as an
exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.13, p. 122. The explicit increasing closed sets and the pointwise equivalence are derived
here. -/
theorem exceptional_set (hn : ∀ x ∈ Box.Icc I, 0 ≤ f x)
    (hz : HasIntegral I IntegrationParams.Riemann f BoxAdditiveMap.volume 0) :
    let F := fun n : ℕ => closure {x ∈ Box.Icc I | 1 / (n + 1 : ℝ) ≤ f x}
    Monotone F ∧ (⋃ n, F n) ⊆ Box.Icc I ∧ volume (⋃ n, F n) = 0 ∧
      ∀ x ∈ Box.Icc I, x ∉ ⋃ n, F n ↔ f x = 0 ∧ ContinuousWithinAt f (Box.Icc I) x := by
  have hb := exists_forall_abs_le_of_integrable_riemann hz.integrable
  have hnull := (hasIntegral_zero_iff hb hn).mp hz
  refine ⟨?_, iUnion_subset fun n => ?_, measure_iUnion_null fun n => hnull _ (by positivity), ?_⟩
  · intro m n hmn; apply closure_mono
    intro x hx; refine ⟨hx.1, le_trans ?_ hx.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  · exact closure_minimal (fun _ hx => hx.1) I.isCompact_Icc.isClosed
  · intro x hx; rw [zero_continuous_iff hx hn]; constructor
    · intro h c hc hcl
      obtain ⟨n, hlt⟩ := exists_nat_one_div_lt hc
      have hs : {y ∈ Box.Icc I | c ≤ f y} ⊆ {y ∈ Box.Icc I | 1 / (n + 1 : ℝ) ≤ f y} :=
        fun _ hy => ⟨hy.1, hlt.le.trans hy.2⟩
      exact h (mem_iUnion.mpr ⟨n, closure_mono hs hcl⟩)
    · intro h hU; obtain ⟨n, hmem⟩ := mem_iUnion.mp hU
      exact h (1 / (n + 1 : ℝ)) (by positivity) hmem

end RiemannNullSuperlevels
