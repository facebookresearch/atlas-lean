/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ExtendFrom

/-!
# Extrema on an open interval with a common endpoint limit

Extending to the closed interval adds just one candidate to the image: the common endpoint
limit. It may be a missing minimum or a missing maximum, but cannot be both.
-/

public section

open Set Filter Topology

namespace Real

private lemma closed_image_with_endpoint {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) (ha : Tendsto f (𝓝[>] a) (𝓝 L))
    (hb : Tendsto f (𝓝[<] b) (𝓝 L)) :
    IsCompact (insert L (f '' Ioo a b)) ∧ L ∈ closure (f '' Ioo a b) := by
  let F := extendFrom (Ioo a b) f
  have hF : ContinuousOn F (Icc a b) := continuousOn_Icc_extendFrom_Ioo hf ha hb
  have hFa : F a = L := eq_lim_at_left_extendFrom_Ioo hab ha
  have hFb : F b = L := eq_lim_at_right_extendFrom_Ioo hab hb
  have he : EqOn F f (Ioo a b) := fun x hx ↦ extendFrom_extends hf x hx
  have hi : F '' Icc a b = insert L (f '' Ioo a b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hin
      · exact Or.inl hFa
      · exact Or.inl hFb
      · exact Or.inr ⟨x, hin, (he hin).symm⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨a, left_mem_Icc.mpr hab.le, hFa⟩
      · exact ⟨x, Ioo_subset_Icc_self hx, he hx⟩
  refine ⟨hi ▸ isCompact_Icc.image_of_continuousOn hF, ?_⟩
  have hcl : ContinuousOn F (closure (Ioo a b)) := by rwa [closure_Ioo hab.ne]
  have hs := hcl.image_closure
  rw [closure_Ioo hab.ne, hi, he.image_eq] at hs
  exact hs (mem_insert _ _)

/-- **The only possible missing image value is the common endpoint limit.**
Suppose $a<b$, $f$ is continuous on $(a,b)$, and $f$ tends to $L$ from inside the interval
at both ends. The closure of $f((a,b))$ is $f((a,b))\cup\{L\}$. The image itself is compact
if and only if some point of $(a,b)$ is mapped to $L$.

Source: The extremum question for $a=0$, $b=1$, $L=0$ is posed in Jiří Lebl, *Basic Analysis I*,
v6.3, §3.3, Exercise 3.3.3, p. 136, https://www.jirka.org/ra/. The closure formula and
compactness criterion are derived here. -/
theorem image_Ioo_common_endpoint_closure_and_compactness {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) (ha : Tendsto f (𝓝[>] a) (𝓝 L))
    (hb : Tendsto f (𝓝[<] b) (𝓝 L)) :
    closure (f '' Ioo a b) = insert L (f '' Ioo a b) ∧
      (IsCompact (f '' Ioo a b) ↔ L ∈ f '' Ioo a b) := by
  obtain ⟨hc, hl⟩ := closed_image_with_endpoint hab hf ha hb
  refine ⟨Subset.antisymm (closure_minimal (subset_insert _ _) hc.isClosed)
    (insert_subset hl subset_closure), ?_⟩
  exact ⟨fun h ↦ h.isClosed.closure_eq ▸ hl, fun h ↦ insert_eq_of_mem h ▸ hc⟩

private lemma attains_min_iff {X Y : Type*} [LinearOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] {f : X → Y} {s : Set X} {L : Y}
    (hc : IsCompact (insert L (f '' s))) (hl : L ∈ closure (f '' s)) :
    (∃ x ∈ s, IsMinOn f s x) ↔ ∃ x ∈ s, f x ≤ L := by
  constructor
  · rintro ⟨x, hx, hm⟩
    have hbound : f x ∈ lowerBounds (f '' s) := by
      rintro _ ⟨y, hy, rfl⟩; exact isMinOn_iff.mp hm y hy
    rw [← lowerBounds_closure] at hbound
    exact ⟨x, hx, hbound hl⟩
  · rintro ⟨y, hy, hle⟩
    obtain ⟨m, hm⟩ := hc.exists_isLeast (insert_nonempty _ _)
    have hmem : m ∈ f '' s := by
      rcases hm.1 with h | h
      · have hmy := hm.2 (mem_insert_of_mem L (mem_image_of_mem f hy))
        exact ⟨y, hy, le_antisymm (h ▸ hle) hmy⟩
      · exact h
    obtain ⟨x, hx, rfl⟩ := hmem
    exact ⟨x, hx, isMinOn_iff.mpr (fun z hz ↦ hm.2 (mem_insert_of_mem L (mem_image_of_mem f hz)))⟩

/-- **Which extrema are attained when both endpoint limits agree.**
Let $f$ be continuous on $(a,b)$, where $a<b$, with common finite one-sided endpoint limit $L$.
The function attains a minimum on $(a,b)$ precisely when one of its values is at most $L$.
It attains a maximum there precisely when one of its values is at least $L$.

Source: Attainment of at least one extremum in the zero-limit unit-interval case is posed in
Jiří Lebl, *Basic Analysis I*, v6.3, §3.3, Exercise 3.3.3, p. 136, https://www.jirka.org/ra/.
The separate necessary and sufficient conditions are derived here. -/
theorem extrema_Ioo_common_endpoint_iff {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) (ha : Tendsto f (𝓝[>] a) (𝓝 L))
    (hb : Tendsto f (𝓝[<] b) (𝓝 L)) :
    ((∃ x ∈ Ioo a b, IsMinOn f (Ioo a b) x) ↔ ∃ x ∈ Ioo a b, f x ≤ L) ∧
      ((∃ x ∈ Ioo a b, IsMaxOn f (Ioo a b) x) ↔ ∃ x ∈ Ioo a b, L ≤ f x) := by
  obtain ⟨hc, hl⟩ := closed_image_with_endpoint hab hf ha hb
  exact ⟨attains_min_iff hc hl, attains_min_iff (Y := ℝᵒᵈ) (f := f) hc hl⟩

/-- **An extremum on the open unit interval with zero boundary limits.**
A continuous real function on $(0,1)$ approaching zero at each endpoint has an absolute minimum
or an absolute maximum attained inside $(0,1)$.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.3,
Exercise 3.3.3, p. 136, https://www.jirka.org/ra/. -/
theorem exists_extremum_Ioo_zero_endpoint_limits {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 0)) (h₁ : Tendsto f (𝓝[<] 1) (𝓝 0)) :
    (∃ x ∈ Ioo 0 1, IsMinOn f (Ioo 0 1) x) ∨ ∃ x ∈ Ioo 0 1, IsMaxOn f (Ioo 0 1) x := by
  obtain ⟨hmin, hmax⟩ := extrema_Ioo_common_endpoint_iff zero_lt_one hf h₀ h₁
  have hx : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  rcases le_total (f (1 / 2)) 0 with h | h
  · exact Or.inl (hmin.mpr ⟨_, hx, h⟩)
  · exact Or.inr (hmax.mpr ⟨_, hx, h⟩)

end Real
