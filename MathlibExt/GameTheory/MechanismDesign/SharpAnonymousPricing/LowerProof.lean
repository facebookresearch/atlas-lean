/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Lower
public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Constraint
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Canonical

@[expose] public section

/-! # The lower half of JQ Theorem 1, proved

The SPM/AP lane proves Jin et al.'s lower family as
`SequentialAnonymousGap.exists_equalRevenue_triangular_family`: for every `ε > 0` a list of
triangular parameters with `x (1 - x/(x+1) ∏ Fᵢ(x)) ≤ 1` at every price `x ≥ 0` and
`C* - ε ≤ 1 + SPM(list)`. This file identifies its list-level quantities with this lane's
measure-level ones (`triLaw` CDFs, the `Fin`-indexed SPM sum via `seqRevenueList_ofFn`, `cStar`)
and so proves `JinTriangularLowerFamily` and, through the finite `Tri(∞)` bridge, `JQTheorem1Lower`.
-/

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private lemma triLaw_leftCDF_eq_triRefuse {v q p : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 ≤ p) : leftCDF (triLaw v q) p = SequentialAnonymousGap.triRefuse v q p := by
  unfold SequentialAnonymousGap.triRefuse
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simp only [le_refl, ↓reduceIte]
    rw [triLaw_leftCDF hv hq0 hq1 le_rfl hv.le]; simp
  · simp only [not_le.mpr hp', ↓reduceIte]
    by_cases h : v < p
    · simp only [h, ↓reduceIte]; exact triLaw_leftCDF_of_lt hv hq0 hq1 h
    · simp only [h, ↓reduceIte]
      rw [triLaw_leftCDF hv hq0 hq1 hp (not_lt.mp h)]; ring_nf

private lemma prod_leftCDF_eq_triProd (l : List (ℝ × ℝ))
    (hl : ∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) {p : ℝ} (hp : 0 ≤ p) :
    ∏ i : Fin l.length, leftCDF (triLaw (l.get i).1 (l.get i).2) p =
      SequentialAnonymousGap.triProd l p := by
  unfold SequentialAnonymousGap.triProd
  rw [← List.prod_ofFn]
  congr 1
  have : (List.ofFn fun i : Fin l.length => leftCDF (triLaw (l.get i).1 (l.get i).2) p) =
      (List.ofFn l.get).map (fun a => leftCDF (triLaw a.1 a.2) p) := by
    rw [List.map_ofFn]; rfl
  rw [this, List.ofFn_get]
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨h1, h2, h3⟩ := hl a ha
  exact triLaw_leftCDF_eq_triRefuse h1 h2 h3 hp

/-- **Equal-revenue and triangular lower-bound family for anonymous pricing.** For every `ε > 0`,
there exist `m : ℕ` and positive parameters `v i > 0`, `q i ∈ (0, 1)` (`i : Fin m`) such that the
independent instance `Fin.cons triInf (fun i => triLaw (v i) (q i))` has anonymous-pricing revenue
`apRevenueAt ... p ≤ 1` at every price `p ≥ 0`, and the parameters satisfy
`cStar - ε ≤ 1 + ∑ k, v k * q k * ∏ j ∈ Finset.univ.filter (· < k), (1 - q j)`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §1 and §6 (Theorem 3 / Example
1). -/
theorem jinTriangularLowerFamily : JinTriangularLowerFamily := by
  intro ε hε
  obtain ⟨l, hl, hAP, hsum⟩ := SequentialAnonymousGap.exists_equalRevenue_triangular_family hε
  refine ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2,
    fun i => (hl _ (List.get_mem l i)).1, fun i => (hl _ (List.get_mem l i)).2.1,
    fun i => (hl _ (List.get_mem l i)).2.2, fun p hp => ?_, ?_⟩
  · rw [apRevenueAt_cons_triInf _ hp, prod_leftCDF_eq_triProd l hl hp]
    exact hAP p hp
  · have hrev : SequentialAnonymousGap.seqRevenueList l =
        ∑ k : Fin l.length, (l.get k).1 * (l.get k).2 *
          ∏ j ∈ Finset.univ.filter (· < k), (1 - (l.get j).2) := by
      have hof := SequentialAnonymousGap.seqRevenueList_ofFn
        (fun k : Fin l.length => (l.get k).1) (fun k : Fin l.length => (l.get k).2)
      have hlist : (List.ofFn fun k : Fin l.length => ((l.get k).1, (l.get k).2)) = l := by
        simpa only [Prod.mk.eta] using List.ofFn_get l
      rw [hlist] at hof
      rw [hof]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_filter]
    simpa only [hrev] using hsum

/-- **Lower half of the tight anonymous-pricing approximation ratio `C*`.** For every `ε > 0`, there
exist `n : ℕ`, `n` independent regular nonnegative buyer distributions `μ : Fin n → Measure ℝ`, an
anonymous-pricing upper bound `B > 0` with `apRevenueAt μ p ≤ B` for every `p ≥ 0`, and a direct
mechanism `M` satisfying `M.IsBayesOptimalCandidate μ`: it is ex-post feasible, has integrable
own-report allocation and payment slices and integrable coordinate payments, and for each buyer is
incentive-compatible against every real misreport and interim individually rational for almost
every truthful type. Its expected revenue is at least `(cStar - ε) * B`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Theorem 1 (lower-bound half) and
§6 (Theorem 3). -/
theorem jqTheorem1Lower : JQTheorem1Lower :=
  jqTheorem1Lower_of_jinTriangularLowerFamily jinTriangularLowerFamily

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
