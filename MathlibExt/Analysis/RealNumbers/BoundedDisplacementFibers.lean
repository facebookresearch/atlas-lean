/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Fibers of continuous real functions with bounded displacement

Two parallel lines bracketing a graph locate each fiber in a compact interval. Even if
the graph crosses the same level several times, its first and last crossings each move
strictly to the right as the level increases.
-/

public section

open Set

namespace Real

variable {f : ℝ → ℝ} {a b : ℝ}

/-- **Nonempty compact fibers of a real function with bounded displacement.**
Suppose $f:\mathbb R\to\mathbb R$ is continuous and $x+a\le f(x)\le x+b$ for every $x$.
For each $y\in\mathbb R$, its fiber $f^{-1}(\{y\})$ is nonempty and compact, and lies
in the closed interval $[y-b,y-a]$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercise 3.3.12, p. 137, https://www.jirka.org/ra/. The exercise asks for the range with
$a=0$ and $b=1$; the general bounds and the compactness and location of each fiber are derived
here. -/
theorem nonempty_compact_fiber_of_bounded_displacement (hf : Continuous f)
    (h : ∀ x, x + a ≤ f x ∧ f x ≤ x + b) (y : ℝ) :
    (f ⁻¹' {y}).Nonempty ∧ IsCompact (f ⁻¹' {y}) ∧ f ⁻¹' {y} ⊆ Icc (y - b) (y - a) := by
  have sub : f ⁻¹' {y} ⊆ Icc (y - b) (y - a) := by
    intro x hx
    change f x = y at hx
    obtain ⟨hl, hu⟩ := h x
    constructor <;> linarith
  have hab : a ≤ b := by linarith [(h 0).1, (h 0).2]
  have hends : y ∈ Icc (f (y - b)) (f (y - a)) := by
    constructor <;> linarith [(h (y - b)).2, (h (y - a)).1]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (sub_le_sub_left hab y) hf.continuousOn hends
  exact ⟨⟨x, hx⟩, isCompact_Icc.of_isClosed_subset (isClosed_singleton.preimage hf) sub, sub⟩

/-- **Full range of a continuous function between the identity and its unit translate.**
If $f:\mathbb R\to\mathbb R$ is continuous and $x\le f(x)\le x+1$ for every real $x$,
then the range of $f$ is all of $\mathbb R$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercise 3.3.12, p. 137, https://www.jirka.org/ra/. The exercise asks for the range; the
full-range answer is derived here. -/
theorem range_eq_univ_of_between_self_and_add_one (hf : Continuous f)
    (h : ∀ x, x ≤ f x ∧ f x ≤ x + 1) : range f = univ := by
  apply range_eq_univ.mpr
  intro y
  obtain ⟨x, hx⟩ := (nonempty_compact_fiber_of_bounded_displacement (a := 0) (b := 1) hf
    (by simpa using h) y).1
  exact ⟨x, hx⟩

/-- **Strictly increasing least and greatest right inverses.**
Suppose $f:\mathbb R\to\mathbb R$ is continuous and $x+a\le f(x)\le x+b$ for all $x$.
There exist strictly increasing functions $l,r:\mathbb R\to\mathbb R$ such that
$f(l(y))=f(r(y))=y$ for every $y$, with $l(y)$ the least preimage of $y$ and $r(y)$
its greatest preimage. No monotonicity of $f$ is assumed.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercise 3.3.12, p. 137, https://www.jirka.org/ra/. The exercise asks which levels are
attained; the extremal right inverses, their strict increase, and the general displacement
bounds are derived here. -/
theorem exists_strictMono_extremal_rightInverses_of_bounded_displacement (hf : Continuous f)
    (h : ∀ x, x + a ≤ f x ∧ f x ≤ x + b) :
    ∃ l r : ℝ → ℝ, StrictMono l ∧ StrictMono r ∧ Function.RightInverse l f ∧
      Function.RightInverse r f ∧
      ∀ y, IsLeast (f ⁻¹' {y}) (l y) ∧ IsGreatest (f ⁻¹' {y}) (r y) := by
  let l (y : ℝ) := sInf (f ⁻¹' {y})
  let r (y : ℝ) := sSup (f ⁻¹' {y})
  have hl (y : ℝ) : IsLeast (f ⁻¹' {y}) (l y) := by
    obtain ⟨hne, hc, _⟩ := nonempty_compact_fiber_of_bounded_displacement hf h y
    exact hc.isLeast_sInf hne
  have hr (y : ℝ) : IsGreatest (f ⁻¹' {y}) (r y) := by
    obtain ⟨hne, hc, _⟩ := nonempty_compact_fiber_of_bounded_displacement hf h y
    exact hc.isGreatest_sSup hne
  have fl (y : ℝ) : f (l y) = y := (hl y).1
  have fr (y : ℝ) : f (r y) = y := (hr y).1
  refine ⟨l, r, ?_, ?_, fl, fr, fun y ↦ ⟨hl y, hr y⟩⟩
  · intro y z hyz
    have hleft : y - b ≤ l z := by linarith [(h (l z)).2, fl z]
    have hy : y ∈ Icc (f (y - b)) (f (l z)) :=
      ⟨by linarith [(h (y - b)).2], by rw [fl]; exact hyz.le⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hleft hf.continuousOn hy
    have hlt : t < l z := ht.2.lt_of_ne fun eq ↦
      hyz.ne (he.symm.trans ((congrArg f eq).trans (fl z)))
    exact ((hl y).2 (show t ∈ f ⁻¹' {y} from he)).trans_lt hlt
  · intro y z hyz
    have hright : r y ≤ z - a := by linarith [(h (r y)).1, fr y]
    have hz : z ∈ Icc (f (r y)) (f (z - a)) :=
      ⟨by rw [fr]; exact hyz.le, by linarith [(h (z - a)).1]⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hright hf.continuousOn hz
    have hlt : r y < t := ht.1.lt_of_ne fun eq ↦
      hyz.ne ((fr y).symm.trans ((congrArg f eq).trans he))
    exact hlt.trans_le ((hr z).2 (show t ∈ f ⁻¹' {z} from he))

end Real
