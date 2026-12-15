/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Left-continuous representatives of monotone real functions

The value obtained by taking limits from the left can differ from the original value only at a
discontinuity. On the entire real line, countable modifications of this kind are unique.
-/

public section

open Set Function Filter Topology

namespace Real

/-- **The left-limit modification changes at most countably many values.** Let $A$ be a linearly
ordered set with its order topology. If $f:A\to\mathbb R$ is nondecreasing or nonincreasing, the
set of points where $f$ differs from its left limit is countable. By Mathlib’s `leftLim`
convention, the left limit at a point with trivial left-neighborhood filter is the value of $f$
at that point.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.6,
Exercise 3.6.9 (posed as an exercise), p. 153, asks for a representative on a real interval; this
result identifying its exceptional set in an arbitrary linearly ordered domain is derived here. -/
theorem countable_leftLim_ne_of_monotone_or_antitone {A : Type*} [LinearOrder A]
    [TopologicalSpace A] [OrderTopology A] {f : A → ℝ} (h : Monotone f ∨ Antitone f) :
    {x | leftLim f x ≠ f x}.Countable := by
  have hdisc : {x | ¬ ContinuousAt f x}.Countable :=
    h.elim Monotone.countable_not_continuousAt Antitone.countable_not_continuousAt
  apply Set.Countable.mono (s₂ := {x | ¬ ContinuousAt f x}) _ hdisc
  intro x hx hc
  exact hx hc.continuousWithinAt.leftLim_eq

/-- **A left-continuous representative on a real interval.** Let $I$ be an interval of real
numbers and let $f:I\to\mathbb R$ be nondecreasing or nonincreasing. There is a real function
$g$ on $I$ that differs from $f$ at only countably many points and whose limit from the left at
$c$ equals $g(c)$ whenever $I$ contains a point less than $c$. This also holds for empty and
singleton intervals.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.6, Exercise 3.6.9, p. 153; including the
empty and singleton cases is derived here. -/
theorem exists_leftContinuous_representative {I : Set ℝ} [I.OrdConnected] {f : I → ℝ}
    (hf : Monotone f ∨ Antitone f) :
    ∃ g : I → ℝ, {x | g x ≠ f x}.Countable ∧
      ∀ x : I, (∃ y : I, y < x) → Tendsto g (𝓝[<] x) (𝓝 (g x)) := by
  refine ⟨leftLim f, countable_leftLim_ne_of_monotone_or_antitone hf, fun x _ => ?_⟩
  have h := hf.elim (fun h => h.tendsto_leftLim x) (fun h => h.tendsto_leftLim x)
  exact ((continuousWithinAt_leftLim_Iic h).mono Iio_subset_Iic_self).tendsto

/-- **Left-continuous real functions are determined outside a countable set.** If two real
functions on $\mathbb R$ are left-continuous at every point and disagree at only countably many
points, then they are equal.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.6,
Exercise 3.6.9 (posed as an exercise), p. 153, requests existence for monotone functions; this
uniqueness principle on the whole line is derived here. -/
theorem eq_of_leftContinuous_of_countable_ne {f g : ℝ → ℝ}
    (hf : ∀ x, Tendsto f (𝓝[<] x) (𝓝 (f x))) (hg : ∀ x, Tendsto g (𝓝[<] x) (𝓝 (g x)))
    (he : {x | f x ≠ g x}.Countable) : f = g := by
  let S := {x | f x ≠ g x}ᶜ
  have hd : Dense S := he.dense_compl ℝ
  funext x
  let T := Iio x ∩ S
  have hs : Iio x ⊆ closure T := hd.open_subset_closure_inter isOpen_Iio
  have hx : x ∈ closure T := by
    apply (closure_minimal hs isClosed_closure)
    simp [closure_Iio]
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hfilter : 𝓝[T] x ≤ 𝓝[<] x := nhdsWithin_mono _ inter_subset_left
  have heq : EqOn f g T := fun _ hy => not_not.mp hy.2
  exact tendsto_nhds_unique (((hf x).mono_left hfilter).congr' heq.eventuallyEq_nhdsWithin)
    ((hg x).mono_left hfilter)

end Real
