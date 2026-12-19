/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Iteration
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Topology.UnitInterval

/-!
# Thresholds versus expectation-thresholds

The uniform Kahn–Kalai bound $p_c \le 6\, q_c \log_2(2\ell)$ for every family of subsets of a
finite type with at most $\ell \ge 1$ elements each, where $p_c$ is the supremum of the
$p \in (0, 1)$ at which the $p$-biased product measure (`ProbabilityTheory.setBernoulli`) gives
the generated increasing family probability at most $1/2$, and $q_c$ is the supremum of the
$q \in (0, 1)$ at which the family has a cover of cost $\sum_{S \in G} q^{|S|} \le 1/2$.

Source: B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*
(arXiv:2306.12576v1), §1, p. 1 (the definitions of $p_c$ and $q_c$) and §2.3, pp. 5–6 (the bound,
with `L = 6`), after J. Park and H. T. Pham, *A proof of
the Kahn–Kalai conjecture* (arXiv:2203.17207v2; J. Amer. Math. Soc. 37 (2024)).
-/

@[expose] public section

namespace KahnKalai

open Finset MeasureTheory ProbabilityTheory unitInterval

/-- The `p`-biased product measure of the subsets of `X` containing a member of a finite family
`H` of finite sets is `upProb p H`. -/
theorem setBernoulli_real_exists_subset {X : Type*} [Fintype X] [DecidableEq X] (p : I)
    (H : Finset (Finset X)) :
    setBer((Set.univ : Set X), p).real {s : Set X | ∃ S ∈ H, (S : Set X) ⊆ s} =
      upProb (p : ℝ) H := by
  classical
  let good := univ.filter (fun V : Finset X ↦ ∃ S ∈ H, S ⊆ V)
  have he : {s : Set X | ∃ S ∈ H, (S : Set X) ⊆ s} =
      ⋃ V ∈ good, ({(V : Set X)} : Set (Set X)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, good, mem_filter_univ]
    constructor
    · rintro ⟨S, hS, hsub⟩
      refine ⟨(Set.toFinite s).toFinset, ⟨S, hS, ?_⟩, by simp⟩
      simpa [← Finset.coe_subset] using hsub
    · rintro ⟨V, ⟨S, hS, hSV⟩, rfl⟩
      exact ⟨S, hS, Finset.coe_subset.mpr hSV⟩
  rw [he, measureReal_biUnion_finset, upProb]
  · refine sum_congr rfl fun V _ ↦ ?_
    rw [setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ, bweight,
      Set.ncard_coe_finset, ← Finset.coe_univ, ← Finset.coe_sdiff, Set.ncard_coe_finset,
      Finset.compl_eq_univ_sdiff]
  · exact fun _ _ _ _ hVW ↦ Set.disjoint_singleton.mpr (Finset.coe_injective.ne hVW)
  · exact fun _ _ ↦ measurableSet_singleton _

/-- **Thresholds versus expectation-thresholds** (Park–Pham; Park–Vondrák, §1 and §2.3). Let $X$
be a finite type, $r \ge 1$, and $H$ a family of subsets of $X$ with at most $r$ elements each; let
$\langle H \rangle$ be its upward closure. Then
$$p_c \le 6\, q_c \log_2(2r),$$
where $p_c$ is the supremum in $[0, 1]$ of the $p \in (0, 1)$ with
$\mu_p(\langle H \rangle) \le 1/2$, for the $p$-biased product measure $\mu_p$ on subsets of
$X$, and $q_c$ is the supremum in $[0, 1]$ of the $q \in (0, 1)$ for which some finite family
$G$ with $\sum_{S \in G} q^{|S|} \le 1/2$ covers $\langle H \rangle$ (every member of
$\langle H \rangle$ contains a member of $G$). -/
theorem threshold_le_six_mul_expectationThreshold {X : Type*} [Finite X] (H : Set (Set X))
    {r : ℕ} (hr : 1 ≤ r) (hH : ∀ S ∈ H, S.ncard ≤ r) :
    ((sSup {p : I | p ∈ Set.Ioo 0 1 ∧
        setBer(Set.univ, p).real (upperClosure H : Set (Set X)) ≤ 2⁻¹} : I) : ℝ) ≤
      6 * ((sSup {q : I | q ∈ Set.Ioo (0 : I) 1 ∧ ∃ G : Finset (Set X),
        (∀ T ∈ (upperClosure H : Set (Set X)), ∃ S ∈ G, S ⊆ T) ∧
          ∑ S ∈ G, (q : ℝ) ^ S.ncard ≤ 2⁻¹} : I) : ℝ) * Real.logb 2 (2 * (r : ℝ)) := by
  classical
  let _ := Fintype.ofFinite X
  set qc : I := sSup {q : I | q ∈ Set.Ioo (0 : I) 1 ∧ ∃ G : Finset (Set X),
        (∀ T ∈ (upperClosure H : Set (Set X)), ∃ S ∈ G, S ⊆ T) ∧
          ∑ S ∈ G, (q : ℝ) ^ S.ncard ≤ 2⁻¹}
  set ℓ := Real.logb 2 (2 * (r : ℝ)) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hqc0 : (0 : ℝ) ≤ qc := qc.2.1
  by_cases hbig : 1 ≤ 6 * (qc : ℝ) * ℓ
  · exact (unitInterval.le_one _).trans hbig
  push Not at hbig
  let t : I := ⟨6 * qc * ℓ, by positivity, hbig.le⟩
  suffices h : sSup {p : I | p ∈ Set.Ioo 0 1 ∧
      setBer(Set.univ, p).real (upperClosure H : Set (Set X)) ≤ 2⁻¹} ≤ t from h
  refine sSup_le fun p ⟨⟨hp0, _⟩, hmeas⟩ ↦ ?_
  change (p : ℝ) ≤ 6 * qc * ℓ
  by_contra hlt
  push Not at hlt
  have hp0' : (0 : ℝ) < p := hp0
  have hqcp : (qc : ℝ) < p / (6 * ℓ) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨q, hq1, hq2⟩ := exists_between hqcp
  have hq0 : 0 < q := hqc0.trans_lt hq1
  have hq6 : 6 * q * ℓ < p := by
    rw [lt_div_iff₀ (by positivity)] at hq2
    linarith
  have hqlt : q < 1 := by nlinarith [unitInterval.le_one p]
  let Hf : Finset (Finset X) := univ.filter (fun S => (S : Set X) ∈ H)
  have hHf : ∀ S ∈ Hf, S.card ≤ r := fun S hS ↦ by
    simpa [Set.ncard_coe_finset] using hH _ (mem_filter.1 hS).2
  have hevent : {s : Set X | ∃ S ∈ Hf, (S : Set X) ⊆ s} =
      (upperClosure H : Set (Set X)) := by
    ext s
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_upperClosure, Hf, mem_filter_univ]
    constructor
    · rintro ⟨S, hS, hSs⟩
      exact ⟨_, hS, hSs⟩
    · rintro ⟨a, ha, has⟩
      exact ⟨(Set.toFinite a).toFinset, by simpa using ha, by simpa using has⟩
  have hcost : 1 / 2 < cost q Hf := by
    by_contra hc
    push Not at hc
    obtain ⟨G, hG, hGe⟩ := exists_isCover_ecost_eq_cost q Hf
    let q' : I := ⟨q, hq0.le, hqlt.le⟩
    have hmem : q' ∈ {q : I | q ∈ Set.Ioo (0 : I) 1 ∧ ∃ G : Finset (Set X),
        (∀ T ∈ (upperClosure H : Set (Set X)), ∃ S ∈ G, S ⊆ T) ∧
          ∑ S ∈ G, (q : ℝ) ^ S.ncard ≤ 2⁻¹} := by
      refine ⟨⟨hq0, hqlt⟩, G.image (↑), fun T hT ↦ ?_, ?_⟩
      · rw [← hevent] at hT
        obtain ⟨S, hS, hST⟩ := hT
        obtain ⟨U, hU, hUS⟩ := hG S hS
        exact ⟨U, mem_image_of_mem _ hU, (coe_subset.2 hUS).trans hST⟩
      · rw [sum_image fun _ _ _ _ h ↦ coe_injective h]
        have : ecost q G ≤ 1 / 2 := hGe ▸ hc
        simpa [ecost, Set.ncard_coe_finset] using this
    have : q ≤ qc := le_sSup hmem
    linarith
  have hup := half_lt_upProb_of_half_lt_cost hq0 hqlt hr Hf hHf hcost hq6.le (unitInterval.le_one p)
  rw [← setBernoulli_real_exists_subset, hevent] at hup
  linarith

end KahnKalai
