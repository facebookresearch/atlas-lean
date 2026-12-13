/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.ProperRays
public import Mathlib.Topology.Sequences
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Alternating proper rays in products -/

public noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped NNReal OnePoint

namespace RayAccessibility

variable {X Y Z : Type*}

private lemma paste [TopologicalSpace Z] {a : ℕ → Z} (p : ∀ n, Path (a n) (a (n + 1))) :
    ∃ f : C(ℝ≥0, Z), f 0 = a 0 ∧ ∀ t : ℝ≥0, f t ∈ range (p ⌊t⌋₊) := by
  let seg (n : ℕ) := Icc (n : ℝ≥0) (n + 1)
  let g (n : ℕ) (t : ℝ≥0) := (p n).extend ((t : ℝ) - n)
  let f (t : ℝ≥0) := g ⌊t⌋₊ t
  have lf : LocallyFinite seg := by
    intro t; obtain ⟨N,hN⟩ := exists_nat_gt t
    refine ⟨Iio (N : ℝ≥0), Iio_mem_nhds hN, (finite_Iio N).subset ?_⟩
    rintro n ⟨z,hz,hn⟩; exact_mod_cast (show (n : ℝ≥0) < N from hz.1.trans_lt hn)
  have cov : ⋃ n, seg n = univ := eq_univ_of_forall fun t ↦ mem_iUnion.mpr
    ⟨⌊t⌋₊,Nat.floor_le (show 0 ≤ t from bot_le),(Nat.lt_floor_add_one t).le⟩
  have agree (n : ℕ) : EqOn f (g n) (seg n) := by
    rintro t ⟨hl,hr⟩; rcases hr.lt_or_eq with he | he
    · change g ⌊t⌋₊ t = _; rw [(Nat.floor_eq_iff (show 0 ≤ t from bot_le)).mpr ⟨hl,he⟩]
    · subst t; change (p ⌊(n : ℝ≥0)+1⌋₊).extend _ = (p n).extend _
      rw [show ⌊(n : ℝ≥0)+1⌋₊ = n+1 by exact_mod_cast (Nat.floor_natCast (R := ℝ≥0) (n + 1))]
      simp
  have hc : Continuous f := lf.continuous cov (fun _ ↦ isClosed_Icc) fun n ↦
    ((p n).continuous_extend.comp (NNReal.continuous_coe.sub continuous_const)).continuousOn.congr
      (agree n)
  refine ⟨⟨f,hc⟩,by simp [f,g],fun t ↦ ?_⟩
  rw [← (p ⌊t⌋₊).extend_range]; exact mem_range_self _

private lemma start_seq [TopologicalSpace X] {x : X} {u : ℕ → X}
    (hu : ∀ n, Joined x (u n)) (he : Tendsto u atTop (cocompact X)) :
    ∃ v : ℕ → X, v 0 = x ∧ (∀ n, Joined (v n) (v (n + 1))) ∧ Tendsto v atTop (cocompact X) := by
  let v : ℕ → X := fun n ↦ Nat.casesOn n x u
  refine ⟨v,rfl,?_,(tendsto_add_atTop_iff_nat 1).mp he⟩
  rintro (_ | n); exacts [hu 0,(hu n).symm.trans (hu (n + 1))]

/-- **Two escaping sequences give a proper product ray.**

If the ordinary path component of $x$ in $X$ contains a sequence escaping every compact
subset of $X$, and the path component of $y$ contains such a sequence in $Y$, there is a
continuous ray starting at $(x,y)$ that escapes every compact subset of $X\times Y$.
The two coordinate projections of the resulting ray need not themselves be proper rays.

Source: Product construction derived here. O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
*Elementary Topology: Problem Textbook*, §19′3x, 19.Nx, p. 102, concerns the extension of
proper maps, not this construction from escaping sequences. -/
theorem staircase [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {u : ℕ → X} {v : ℕ → Y}
    (hu : ∀ n, Joined x (u n)) (hv : ∀ n, Joined y (v n))
    (eu : Tendsto u atTop (cocompact X)) (ev : Tendsto v atTop (cocompact Y)) :
    ∃ r : CocompactMap ℝ≥0 (X × Y), r 0 = (x,y) := by
  classical
  obtain ⟨a,ha,pa,ea⟩ := start_seq hu eu; obtain ⟨b,hb,pb,eb⟩ := start_seq hv ev
  let p n := ((pa n).somePath.prod (Path.refl (b n))).trans
    ((Path.refl (a (n + 1))).prod (pb n).somePath)
  obtain ⟨f,zero,ranges⟩ := paste (a := fun n ↦ (a n,b n)) p
  have alt (t : ℝ≥0) : (f t).2 = b ⌊t⌋₊ ∨ (f t).1 = a (⌊t⌋₊+1) := by
    have h := ranges t; dsimp only [p] at h; rw [Path.trans_range] at h
    rcases h with ⟨z,hz⟩ | ⟨z,hz⟩
    · exact Or.inl (congrArg Prod.snd hz).symm
    · exact Or.inr (congrArg Prod.fst hz).symm
  have floor_top : Tendsto (fun t : ℝ≥0 ↦ ⌊t⌋₊) atTop atTop := by
    apply Filter.tendsto_atTop.mpr; intro n
    filter_upwards [eventually_ge_atTop (n : ℝ≥0)] with t ht
    exact Nat.le_floor ht
  have escape : Tendsto f atTop (cocompact (X × Y)) := by
    apply hasBasis_cocompact.tendsto_right_iff.mpr; intro K hK
    have h₁ := ((ea.comp (tendsto_add_atTop_nat 1)).comp floor_top).eventually
      (hK.image continuous_fst).compl_mem_cocompact
    have h₂ := (eb.comp floor_top).eventually (hK.image continuous_snd).compl_mem_cocompact
    filter_upwards [h₁,h₂] with t h₁' h₂' ht
    rcases alt t with h | h
    · exact h₂' ⟨_,ht,h⟩
    · exact h₁' ⟨_,ht,h⟩
  exact ⟨⟨f,by change Tendsto f _ _; rwa [cocompact_eq_atTop]⟩,zero.trans (Prod.ext ha hb)⟩

private lemma escape_seq [MetricSpace X] {S : Set X} (hn : ¬ IsCompact (closure S)) :
    ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧ Tendsto u atTop (cocompact X) := by
  rw [isCompact_iff_isSeqCompact] at hn; unfold IsSeqCompact at hn; push Not at hn
  obtain ⟨v,hv,h⟩ := hn
  choose u hu close using fun n ↦ Metric.mem_closure_iff.mp (hv n) (1 / (n+1 : ℝ)) (by positivity)
  have approx : Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by simpa [dist_comm] using (close n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u,hu,hasBasis_cocompact.tendsto_right_iff.mpr ?_⟩; intro K hc; by_contra! he
  obtain ⟨z,_,φ,hφ,hz⟩ := hc.isSeqCompact.subseq_of_frequently_in
    (by simpa using he : ∃ᶠ n in atTop, u n ∈ K)
  have ht : Tendsto (v ∘ φ) atTop (𝓝 z) := hz.congr_dist (approx.comp hφ.tendsto_atTop)
  exact h z (isClosed_closure.mem_of_tendsto ht (.of_forall fun n ↦ hv (φ n))) φ hφ ht

private lemma joined_along [TopologicalSpace X] (r : C(ℝ≥0, X)) (t : ℝ≥0) : Joined (r 0) (r t) := by
  let p (z : unitInterval) := Real.toNNReal z.val * t
  refine ⟨⟨⟨fun z ↦ r (p z),r.continuous.comp (by dsimp [p]; fun_prop)⟩,?_,?_⟩⟩
  · change r ((0 : ℝ).toNNReal * t) = _; simp
  · change r ((1 : ℝ).toNNReal * t) = _; simp

/-- **Product accessibility at the one-point compactification.**

For metric spaces $X,Y$, the point $(x,y)$ is joined to infinity in the one-point extension of
$X\times Y$ if and only if one of the following holds: $x$ is joined to infinity in the
one-point extension of $X$; $y$ is joined to infinity in the one-point extension of $Y$; or
both ordinary path components, of $x$ and of $y$, have noncompact closure in their respective
ambient spaces. No local path connectedness is required.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
*Elementary Topology: Problem Textbook*, §19′2x–3x, pp. 101–102. The proper-map extension test
19.Nx does not assert this product criterion. -/
theorem product_iff [MetricSpace X] [MetricSpace Y] (x : X) (y : Y) :
    Joined ((x,y) : OnePoint (X × Y)) ∞ ↔ Joined (x : OnePoint X) ∞ ∨ Joined (y : OnePoint Y) ∞ ∨
      (¬ IsCompact (closure (pathComponent x)) ∧ ¬ IsCompact (closure (pathComponent y))) := by
  simp only [joined_infty_iff]; constructor
  · rintro ⟨r,hr⟩
    let f : C(ℝ≥0, X) := ⟨fun t ↦ (r t).1,continuous_fst.comp r.continuous⟩
    let g : C(ℝ≥0, Y) := ⟨fun t ↦ (r t).2,continuous_snd.comp r.continuous⟩
    have fx : f 0 = x := congrArg Prod.fst hr; have gy : g 0 = y := congrArg Prod.snd hr
    have memF (t) : f t ∈ closure (pathComponent x) := subset_closure (fx ▸ joined_along f t)
    have memG (t) : g t ∈ closure (pathComponent y) := subset_closure (gy ▸ joined_along g t)
    by_cases hX : IsCompact (closure (pathComponent x))
    · refine Or.inr (Or.inl ⟨⟨g,hasBasis_cocompact.tendsto_right_iff.mpr ?_⟩,gy⟩)
      intro K hc; filter_upwards [(cocompact_tendsto r).eventually (hX.prod hc).compl_mem_cocompact]
        with t ht; exact fun hk ↦ ht ⟨memF t,hk⟩
    by_cases hY : IsCompact (closure (pathComponent y))
    · refine Or.inl ⟨⟨f,hasBasis_cocompact.tendsto_right_iff.mpr ?_⟩,fx⟩
      intro K hc; filter_upwards [(cocompact_tendsto r).eventually (hc.prod hY).compl_mem_cocompact]
        with t ht; exact fun hk ↦ ht ⟨hk,memG t⟩
    exact Or.inr (Or.inr ⟨hX,hY⟩)
  · rintro (⟨r,hr⟩ | ⟨r,hr⟩ | ⟨hX,hY⟩)
    · refine ⟨⟨⟨fun t ↦ (r t,y),r.continuous.prodMk continuous_const⟩,
        hasBasis_cocompact.tendsto_right_iff.mpr ?_⟩,Prod.ext hr rfl⟩
      intro K hc; filter_upwards [(cocompact_tendsto r).eventually
        (hc.image continuous_fst).compl_mem_cocompact] with t ht; exact fun hk ↦ ht ⟨_,hk,rfl⟩
    · refine ⟨⟨⟨fun t ↦ (x,r t),continuous_const.prodMk r.continuous⟩,
        hasBasis_cocompact.tendsto_right_iff.mpr ?_⟩,Prod.ext rfl hr⟩
      intro K hc; filter_upwards [(cocompact_tendsto r).eventually
        (hc.image continuous_snd).compl_mem_cocompact] with t ht; exact fun hk ↦ ht ⟨_,hk,rfl⟩
    · obtain ⟨u,hu,eu⟩ := escape_seq hX; obtain ⟨v,hv,ev⟩ := escape_seq hY
      exact staircase hu hv eu ev

end RayAccessibility
