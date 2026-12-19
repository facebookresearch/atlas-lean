/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Composition when the outer limit is punctured

A limit of the outer function away from the intermediate point puts no condition on its
value there. That value matters exactly when the inner function keeps hitting the point.
-/

public section

open Set Filter Topology

namespace Function

/-- **Criterion for composing with an outer punctured limit.**
Let $f:X\to Y$ and $g:Y\to Z$, where $Y$ is a topological space and singletons in the
topological space $Z$ are closed. Along a filter on $X$, suppose $f$ tends to $b$ and
is eventually in $B\subseteq Y$. Suppose $g(y)\to c$ as $y$ approaches $b$ within
$B\setminus\{b\}$. Then $g\circ f$ tends to $c$ along the filter if and only if either
$g(b)=c$ or $f$ eventually avoids $b$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.1, Exercises 3.1.9 and 3.1.14, pp. 120–121, https://www.jirka.org/ra/. The exercises ask for
a sufficient condition and a failure example. The exact filter criterion is derived here. -/
theorem tendsto_comp_punctured_iff {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T1Space Z] {l : Filter X} {B : Set Y} {b : Y} {c : Z} {f : X → Y} {g : Y → Z}
    (hf : Tendsto f l (𝓝[B] b)) (hg : Tendsto g (𝓝[B \ {b}] b) (𝓝 c)) :
    Tendsto (g ∘ f) l (𝓝 c) ↔ g b = c ∨ ∀ᶠ x in l, f x ≠ b := by
  constructor
  · intro hh
    by_cases e : g b = c
    · exact Or.inl e
    · refine Or.inr ((hh.eventually_ne (Ne.symm e)).mono fun x hx hxb ↦ ?_)
      exact hx (congrArg g hxb)
  · rintro (he | havoid)
    · rw [sdiff_eq, nhdsWithin_inter'] at hg
      have hval : ∀ y ∉ ({b} : Set Y)ᶜ, g y = c := by
        intro y hy
        have hyb : y = b := by simpa using hy
        simpa only [hyb] using he
      exact ((tendsto_inf_principal_nhds_iff_of_forall_eq hval).mp hg).comp hf
    · apply hg.comp
      rw [sdiff_eq, nhdsWithin_inter', tendsto_inf]
      exact ⟨hf, tendsto_principal.mpr havoid⟩

/-- **Composition along punctured real domains without cluster-point assumptions.**
Let $A,B\subseteq\mathbb R$ and let $f,g:\mathbb R\to\mathbb R$ satisfy $f(A)\subseteq B$.
Suppose $f(x)$ tends to $b$ as $x$ approaches $a$ within $A\setminus\{a\}$, and $g(y)$
tends to $c$ as $y$ approaches $b$ within $B\setminus\{b\}$. Assume $g(b)=c$ if $b\in B$.
Then $g(f(x))$ tends to $c$ as $x$ approaches $a$ within $A\setminus\{a\}$. Neither
approach point is required to be a cluster point.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.1, Exercise 3.1.9, p. 120, https://www.jirka.org/ra/. The exercise assumes that both approach
points are cluster points; the formulation without those hypotheses is derived here. -/
theorem tendsto_comp_real_of_mapsTo_of_value_at_intermediate {A B : Set ℝ} {a b c : ℝ}
    {f g : ℝ → ℝ} (hmap : MapsTo f A B) (hf : Tendsto f (𝓝[A \ {a}] a) (𝓝 b))
    (hg : Tendsto g (𝓝[B \ {b}] b) (𝓝 c)) (hval : b ∈ B → g b = c) :
    Tendsto (g ∘ f) (𝓝[A \ {a}] a) (𝓝 c) := by
  have hin : ∀ᶠ x in 𝓝[A \ {a}] a, x ∈ A \ {a} := self_mem_nhdsWithin
  have hmem : ∀ᶠ x in 𝓝[A \ {a}] a, f x ∈ B := hin.mono fun _ hx ↦ hmap hx.1
  apply (tendsto_comp_punctured_iff (tendsto_nhdsWithin_iff.mpr ⟨hf, hmem⟩) hg).mpr
  by_cases hb : b ∈ B
  · exact Or.inl (hval hb)
  · exact Or.inr (hmem.mono fun _ hx he ↦ hb (he ▸ hx))

/-- **Composition of relative limits of real functions.**
Let $a$ and $b$ be cluster points of $A,B\subseteq\mathbb R$, respectively, and suppose
$f(A)\subseteq B$ for real functions $f,g$. If $f(x)\to b$ as $x\to a$ through
$A\setminus\{a\}$ and $g(y)\to c$ as $y\to b$ through $B\setminus\{b\}$, with $g(b)=c$
whenever $b\in B$, then $g(f(x))\to c$ as $x\to a$ through $A\setminus\{a\}$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.1, Exercise 3.1.9, p. 120, https://www.jirka.org/ra/. -/
theorem tendsto_comp_real_of_value_at_intermediate {A B : Set ℝ} {a b c : ℝ} {f g : ℝ → ℝ}
    (_ha : AccPt a (𝓟 A)) (_hb : AccPt b (𝓟 B))
    (hmap : MapsTo f A B) (hf : Tendsto f (𝓝[A \ {a}] a) (𝓝 b))
    (hg : Tendsto g (𝓝[B \ {b}] b) (𝓝 c)) (hval : b ∈ B → g b = c) :
    Tendsto (g ∘ f) (𝓝[A \ {a}] a) (𝓝 c) :=
  tendsto_comp_real_of_mapsTo_of_value_at_intermediate hmap hf hg hval

/-- **Punctured limits that fail to compose.**
There are real functions $f,g$ that both tend to zero as their argument tends to zero
through nonzero reals, such that $g(0)\ne0$ and $g\circ f$ does not tend to zero in the
same punctured limit.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.1, Exercise 3.1.14, p. 121, https://www.jirka.org/ra/. The particular functions and the
choice of zero for the approach points and the proposed limit are derived here. -/
theorem exists_punctured_limits_not_tendsto_comp :
    ∃ f g : ℝ → ℝ, Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ Tendsto g (𝓝[≠] 0) (𝓝 0) ∧
      g 0 ≠ 0 ∧ ¬ Tendsto (g ∘ f) (𝓝[≠] 0) (𝓝 0) := by
  let f : ℝ → ℝ := fun _ ↦ 0
  let g : ℝ → ℝ := fun y ↦ if y = 0 then 1 else 0
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := 0)] with x hx
    have hne : x ≠ 0 := hx
    simp [g, hne]
  have ho : Tendsto (g ∘ f) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by simp [g, f, Function.comp_def]
  exact ⟨f, g, tendsto_const_nhds, hg, by simp [g],
    fun hh ↦ one_ne_zero (tendsto_nhds_unique ho hh)⟩

end Function
