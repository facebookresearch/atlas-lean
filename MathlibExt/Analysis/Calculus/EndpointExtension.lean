/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Extending real functions to interval endpoints

Jiří Lebl, *Basic Analysis I*, v6.3, §3.4.2 (continuous extensions) and §4.2, Exercise 4.2.14
(endpoint extensions under assumptions on a derivative).
-/

public section

open Set Filter Topology
open scoped NNReal

namespace RealAnalysis

private theorem exists_limitWithin_of_uniformContinuousOn {s : Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : UniformContinuousOn f s) (hx : x ∈ closure s) : ∃ y, Tendsto f (𝓝[s] x) (𝓝 y) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact cauchy_map_iff_exists_tendsto.mp
    ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hf inf_le_right)

/-- **Endpoint extension criterion for uniform continuity.** For real $a<b$, a real function $f$
is uniformly continuous on $(a,b)$ exactly when there exists a function $g$ continuous on $[a,b]$
that agrees with $f$ on $(a,b)$ and satisfies $f(x)\to g(a)$ as $x\downarrow a$ and
$f(x)\to g(b)$ as $x\uparrow b$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.4.2, Proposition 3.4.6, p. 140,
<https://www.jirka.org/ra/>. -/
theorem uniformContinuousOn_Ioo_iff_exists_extension {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    UniformContinuousOn f (Ioo a b) ↔ ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧
      EqOn g f (Ioo a b) ∧ Tendsto f (𝓝[>] a) (𝓝 (g a)) ∧ Tendsto f (𝓝[<] b) (𝓝 (g b)) := by
  constructor
  · intro hf
    have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
    obtain ⟨A, hA⟩ := exists_limitWithin_of_uniformContinuousOn hf
      (x := a) (by rw [hcl]; exact left_mem_Icc.mpr hab.le)
    obtain ⟨B, hB⟩ := exists_limitWithin_of_uniformContinuousOn hf
      (x := b) (by rw [hcl]; exact right_mem_Icc.mpr hab.le)
    rw [nhdsWithin_Ioo_eq_nhdsGT hab] at hA
    rw [nhdsWithin_Ioo_eq_nhdsLT hab] at hB
    refine ⟨extendFrom (Ioo a b) f, continuousOn_Icc_extendFrom_Ioo hf.continuousOn hA hB,
      fun x hx => extendFrom_extends hf.continuousOn x hx, ?_, ?_⟩
    · rwa [eq_lim_at_left_extendFrom_Ioo hab hA]
    · rwa [eq_lim_at_right_extendFrom_Ioo hab hB]
  · rintro ⟨g, hg, hgf, -, -⟩
    exact ((isCompact_Icc.uniformContinuousOn_of_continuous hg).mono Ioo_subset_Icc_self).congr hgf

/-- **Removing a puncture by uniform continuity.** Suppose that $f$ is real-valued and uniformly
continuous on $(-1,0)\cup(0,1)$. There is a real function $g$ continuous on $(-1,1)$ that agrees
with $f$ throughout the punctured interval, and $f(x)$ tends to $g(0)$ as $x$ tends to $0$ with
$x\ne0$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.4.2, application after Proposition 3.4.6,
p. 141, <https://www.jirka.org/ra/>. -/
theorem exists_continuousOn_extension_punctured_interval {f : ℝ → ℝ}
    (hf : UniformContinuousOn f (Ioo (-1) 0 ∪ Ioo 0 1)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioo (-1) 1) ∧ EqOn g f (Ioo (-1) 0 ∪ Ioo 0 1) ∧
      Tendsto f (𝓝[≠] 0) (𝓝 (g 0)) := by
  let s : Set ℝ := Ioo (-1) 0 ∪ Ioo 0 1
  have hcl : Ioo (-1 : ℝ) 1 ⊆ closure s := by
    simp only [s, closure_union, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0),
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    intro x hx
    rcases le_total x 0 with h | h
    · exact Or.inl ⟨hx.1.le, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  have hz := hcl (show (0 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
  obtain ⟨A, hA⟩ := exists_limitWithin_of_uniformContinuousOn hf hz
  refine ⟨extendFrom s f, continuousOn_extendFrom hcl (fun x hx =>
    exists_limitWithin_of_uniformContinuousOn hf (hcl hx)),
    fun x hx => extendFrom_extends hf.continuousOn x hx, ?_⟩
  rw [extendFrom_eq hz hA]
  apply hA.mono_left
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with x hx hxI
  rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
  · exact Or.inl ⟨hxI.1, h⟩
  · exact Or.inr ⟨h, hxI.2⟩

/-- **Continuous endpoint extension under a derivative bound.** If $f:(0,1)\to\mathbb R$ is
 differentiable and $|f'(x)|$ is bounded on $(0,1)$, there is a real function $g$, continuous on
$[0,1)$, that agrees with $f$ on $(0,1)$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §4.2, Exercise
4.2.14(a), p. 170, <https://www.jirka.org/ra/>. -/
theorem exists_continuous_extension_of_bounded_deriv {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioo 0 1)) (hbound : ∃ C : ℝ≥0, ∀ x ∈ Ioo 0 1, ‖deriv f x‖₊ ≤ C) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ico 0 1) ∧ EqOn g f (Ioo 0 1) := by
  obtain ⟨C, hC⟩ := hbound
  have hLip := (convex_Ioo (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x hx => hd.differentiableAt (isOpen_Ioo.mem_nhds hx)) hC
  obtain ⟨g, hg, heq, -, -⟩ := (uniformContinuousOn_Ioo_iff_exists_extension zero_lt_one f).mp
    hLip.uniformContinuousOn
  exact ⟨g, hg.mono Ico_subset_Icc_self, heq⟩

/-- **Differentiable endpoint extension from a derivative limit.** Let $f:(0,1)\to\mathbb R$ be
 differentiable. If $f'(x)\to L$ as $x\downarrow 0$, then there is a real function $g$ continuous
on $[0,1)$, equal to $f$ on $(0,1)$, with right derivative $L$ at $0$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §4.2, Exercise
4.2.14(c), p. 170, <https://www.jirka.org/ra/>. -/
theorem exists_extension_hasDerivWithinAt_of_tendsto_deriv {f : ℝ → ℝ} {L : ℝ}
    (hd : DifferentiableOn ℝ f (Ioo 0 1)) (hL : Tendsto (deriv f) (𝓝[>] 0) (𝓝 L)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ico 0 1) ∧ EqOn g f (Ioo 0 1) ∧
      HasDerivWithinAt g L (Ici 0) 0 := by
  have hbound : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖deriv f x‖ < ‖L‖ + 1 :=
    hL.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨r, hr, hC⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbound
  let d := min r 1
  have hdpos : 0 < d := lt_min hr zero_lt_one
  have hsub : Ioo 0 d ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (min_le_right ..)
  have hLip : LipschitzOnWith (‖L‖₊ + 1) f (Ioo 0 d) :=
    (convex_Ioo 0 d).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx => hd.differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)))
      (fun x hx => NNReal.coe_le_coe.mp (hC ((Ioo_subset_Ioo_right (min_le_left ..)) hx)).le)
  obtain ⟨g₀, -, -, h₀, -⟩ := (uniformContinuousOn_Ioo_iff_exists_extension hdpos f).mp
    hLip.uniformContinuousOn
  let g := extendFrom (Ioo 0 1) f
  have hg : ContinuousOn g (Ico 0 1) := continuousOn_Ico_extendFrom_Ioo hd.continuousOn h₀
  have heq : EqOn g f (Ioo 0 1) := fun x hx => extendFrom_extends hd.continuousOn x hx
  refine ⟨g, hg, heq, hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 1)
    (hd.congr fun x hx => heq hx) ((hg 0 (by simp)).mono Ioo_subset_Ico_self)
    (Ioo_mem_nhdsGT zero_lt_one) (hL.congr' ?_)⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  exact (heq.deriv isOpen_Ioo hx).symm

end RealAnalysis
