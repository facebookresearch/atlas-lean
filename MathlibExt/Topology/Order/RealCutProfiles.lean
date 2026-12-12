/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

/-!
# Boolean cut profiles of dense subsets of the real line

Given thresholds $D$, record for each real input which members of $D$ lie strictly below it.
Missing thresholds can prevent separation, whereas a threshold lying in the domain can prevent
continuity. Finite coordinate tests also describe the closure of the profiles.
-/

public section

open Set Filter Topology Function

namespace Real

private noncomputable abbrev profile (S D : Set ℝ) (x : S) (t : D) : Bool := decide (t.val < x.val)

private lemma eq_coord {S D : Set ℝ} {ι : Type*} {F : Filter ι} {u : ι → S} {x : S}
    (h : Tendsto (profile S D ∘ u) F (𝓝 (profile S D x))) (t : D) :
    ∀ᶠ i in F, profile S D (u i) t = profile S D x t := by
  simpa only [nhds_discrete, tendsto_pure, comp_apply] using tendsto_pi_nhds.mp h t

/-- **Continuity points of the strict cut profile of a dense real set.**
Let $S$ be dense in the real line and $D$ any set of real thresholds. The map sending $x\in S$
to the Boolean profile $(t<x)_{t\in D}$, in the product of discrete two-point spaces, is
continuous at $x$ if and only if $x\notin D$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.5, p. 272,
https://www.jirka.org/ra/, asks for total separation of the rationals, not a continuity
criterion for threshold coordinates. -/
theorem continuousAt_cut_profile_iff {S D : Set ℝ} (hS : Dense S) (x : S) :
    ContinuousAt (fun (y : S) (t : D) ↦ decide (t.val < y.val)) x ↔ x.val ∉ D := by
  constructor
  · intro hc hx
    let t : D := ⟨x.val, hx⟩
    have he := eq_coord (u := id) (D := D) (x := x) hc t
    have hdown : {y : S | y.val ≤ x.val} ∈ 𝓝 x := by
      change ∀ᶠ y : S in 𝓝 x, y.val ≤ x.val
      simpa [profile, t] using he
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hdown
    obtain ⟨y, hy, hxy, hyε⟩ := hS.exists_between (show x.val < x.val + ε by linarith)
    have hdist : dist (⟨y, hy⟩ : S) x < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
      linarith
    exact hxy.not_ge (hball hdist)
  · intro hx
    apply continuousAt_pi.mpr
    intro t
    change Tendsto _ (𝓝 x) (𝓝 (decide (t.val < x.val)))
    rw [nhds_discrete Bool, tendsto_pure]
    rcases lt_or_gt_of_ne (fun h : t.val = x.val ↦ hx (h ▸ t.property)) with hl | hr
    · filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_gt_nhds hl)]
        with y hy
      simp [hl, hy]
    · filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_lt_nhds hr)]
        with y hy
      simp [hr.not_gt, hy.not_gt]

private lemma reflect_limits {S D : Set ℝ} (hd : Dense D) {ι : Type*} {F : Filter ι}
    {u : ι → S} {x : S} (h : Tendsto (profile S D ∘ u) F (𝓝 (profile S D x))) :
    Tendsto u F (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d, hdD, had, hdx⟩ := hd.exists_between ha
    filter_upwards [eq_coord h ⟨d, hdD⟩] with j hj
    exact had.trans (by simpa [profile, hdx] using hj)
  · intro a ha
    obtain ⟨d, hdD, hxd, hda⟩ := hd.exists_between ha
    filter_upwards [eq_coord h ⟨d, hdD⟩] with j hj
    exact lt_of_le_of_lt (by simpa [profile, hxd.not_gt] using hj) hda

/-- **Embedding criterion for strict cut profiles of a dense real set.**
For dense $S\subseteq\mathbb R$ and arbitrary $D\subseteq\mathbb R$, the map from $S$ into
$\{0,1\}^D$ recording the inequalities $t<x$ is a topological embedding if and only if
$D$ is dense and $S\cap D$ is empty. The domain has its subspace topology and the codomain
its product topology.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.5, p. 272,
https://www.jirka.org/ra/, poses separation of distinct rational points by complementary
open sets. The embedding criterion for arbitrary threshold sets is an extension. -/
theorem isEmbedding_cut_profile_iff {S D : Set ℝ} (hS : Dense S) :
    IsEmbedding (fun (x : S) (t : D) ↦ decide (t.val < x.val)) ↔ Dense D ∧ Disjoint S D := by
  constructor
  · intro he
    refine ⟨dense_iff_exists_between.mpr ?_, Set.disjoint_left.mpr fun x hx ↦
      (continuousAt_cut_profile_iff hS ⟨x, hx⟩).mp he.continuous.continuousAt⟩
    intro a b hab
    obtain ⟨x, hx, hax, hxb⟩ := hS.exists_between hab
    obtain ⟨y, hy, hxy, hyb⟩ := hS.exists_between hxb
    by_contra! hempty
    have hs : profile S D ⟨x, hx⟩ = profile S D ⟨y, hy⟩ := by
      funext t
      by_cases ht : t.val < x
      · simp [profile, ht, ht.trans hxy]
      · have hty : ¬ t.val < y := fun h ↦ (hempty t.val t.2 (hax.trans_le (le_of_not_gt ht)))
          |>.not_gt (h.trans hyb)
        simp [profile, ht, hty]
    exact hxy.ne (congrArg Subtype.val (he.injective hs))
  · rintro ⟨hd, hdis⟩
    have hc : Continuous (profile S D) := continuous_iff_continuousAt.mpr fun x ↦
      (continuousAt_cut_profile_iff hS x).mpr (hdis.notMem_of_mem_left x.2)
    constructor
    · apply isInducing_iff_nhds.mpr
      intro x
      refine le_antisymm (hc.tendsto x).le_comap ?_
      simpa only [Tendsto, map_id] using
        (show Tendsto id (comap (profile S D) (𝓝 (profile S D x))) (𝓝 x) from
          reflect_limits hd tendsto_comap)
    · intro x y he
      apply Subtype.ext
      by_contra hxy
      have sep (a b : S) (hlt : a.val < b.val) : profile S D a ≠ profile S D b := by
        obtain ⟨d, hdD, had, hdb⟩ := hd.exists_between hlt
        intro hab
        have h := congrFun hab ⟨d, hdD⟩
        simp [profile, had.not_gt, hdb] at h
      exact (lt_or_gt_of_ne hxy).elim (fun h ↦ sep x y h he) (fun h ↦ sep y x h he.symm)

/-- **Closure of the strict cut profiles consists of all decreasing Boolean profiles.**
Let $S$ be dense in the real line and $D$ any set of real thresholds. In the Boolean product
$\{0,1\}^D$, the closure of the profiles $(t<x)_{t\in D}$ for $x\in S$ is exactly the set of
antitone profiles, with $0<1$ as the order on the two truth values.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.5, p. 272,
https://www.jirka.org/ra/, asks for total separation of the rationals, not for the closure
of the family of all cut profiles. -/
theorem closure_range_cut_profile {S : Set ℝ} (hS : Dense S) (D : Set ℝ) :
    closure (range (fun (x : S) (t : D) ↦ decide (t.val < x.val))) = {p | Antitone p} := by
  classical
  let _ : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_antitone
    rintro _ ⟨x, rfl⟩ a b hab
    exact Bool.le_iff_imp.mpr fun hb ↦ decide_eq_true ((show a.val ≤ b.val from hab).trans_lt
      (of_decide_eq_true hb))
  · intro p hp
    have hb : (𝓝 p).HasBasis Set.Finite (fun I : Set D ↦ {g | ∀ t ∈ I, g t = p t}) := by
      rw [nhds_pi]; simpa only [nhds_discrete] using hasBasis_pi_pure p
    apply (mem_closure_iff_nhds_basis hb).mpr
    intro I hI
    let L := Subtype.val '' (I ∩ {t | p t = true})
    let U := Subtype.val '' (I ∩ {t | p t = false})
    have hl : L.Finite := (hI.subset inter_subset_left).image _
    have hu : U.Finite := (hI.subset inter_subset_left).image _
    have hsep : ∀ a ∈ L, ∀ b ∈ U, a < b := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩
      by_contra! hba
      have ht := Bool.le_iff_imp.mp (hp (show b ≤ a from hba)) ha.2
      exact Bool.false_ne_true ((show p b = false from hb'.2).symm.trans ht)
    obtain ⟨l, ha, hb'⟩ := hl.exists_between' hu hsep
    obtain ⟨r, hl', hr⟩ := (hl.insert l).exists_between' hu (by
      rintro a (rfl | h) b hbu
      · exact hb' b hbu
      · exact hsep _ h b hbu)
    obtain ⟨x, hx, hlx, hxr⟩ := hS.exists_between (hl' l (mem_insert ..))
    refine ⟨profile S D ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    intro t ht
    cases he : p t with
    | false => simp [profile, (hxr.trans (hr _ ⟨t, ⟨ht, he⟩, rfl⟩)).not_gt]
    | true => simp [profile, (ha _ ⟨t, ⟨ht, he⟩, rfl⟩).trans hlx]

end Real
