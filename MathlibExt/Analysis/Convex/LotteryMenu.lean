/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometry of closed lottery menus -/

open Set

@[expose] public section

namespace MathlibExt.Economics.MenuSupportFunctionsWanted

/-- The finite probability simplex, viewed as a set of real vectors.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §2. -/
def lotterySimplex (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}

/-- The equal-weight lottery on a nonempty prize set.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), footnote 10. -/
noncomputable def uniformLottery (Z : Type*) [Fintype Z] : Z → ℝ :=
  fun _ => 1 / (Fintype.card Z : ℝ)

/-- The mean-zero, Euclidean-unit utility vectors.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §2.1, Eq. (1). -/
def tangentSphere (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1}

/-- The support value of a menu, as a function of the utility vector.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x),
Appendix A, the unnumbered definition immediately before Lemma 6 (p. 289). -/
noncomputable def supportFunction (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) :
    (Z → ℝ) → ℝ :=
  fun u => sSup ((fun p => ∑ z, u z * p z) '' A)

/-- The set of pairwise mixtures of two menus, with a common mixing weight.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §2. -/
def menuMixture (Z : Type*) (A B : Set (Z → ℝ)) (lam : ℝ) : Set (Z → ℝ) :=
  {p | ∃ a ∈ A, ∃ b ∈ B, p = fun z => lam * a z + (1 - lam) * b z}

end MathlibExt.Economics.MenuSupportFunctionsWanted

namespace MathlibExt.Economics.LotteryMenu

open MenuSupportFunctionsWanted

/-- A nonempty closed subset of the finite lottery simplex. Menus need not be convex.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §2. -/
structure Menu (Z : Type*) [Fintype Z] where
  carrier : Set (Z → ℝ)
  nonempty : carrier.Nonempty
  closed : IsClosed carrier
  subset_simplex : carrier ⊆ lotterySimplex Z

/-- The expected utility of a lottery under a fixed utility vector.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §2.1. -/
def payoff {Z : Type*} [Fintype Z] (u p : Z → ℝ) : ℝ := ∑ z, u z * p z

variable {Z : Type*} [Fintype Z]

/-- A menu contains the maximizer of each linear utility, because it is compact.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), Appendix A, Lemma 6.

The finite simplex is bounded by the coordinate box with endpoints zero and one. -/
theorem Menu.compact (A : Menu Z) : IsCompact A.carrier := by
  apply IsCompact.of_isClosed_subset (s := Icc (0 : Z → ℝ) 1) isCompact_Icc A.closed
  intro p hp
  have h : p ∈ lotterySimplex Z := A.subset_simplex hp
  refine ⟨h.1, fun z => ?_⟩
  change p z ≤ (1 : ℝ)
  simpa only [h.2] using
    (Finset.single_le_sum (f := p) (fun i _ => h.1 i) (Finset.mem_univ z))

/-- The one-lottery menu.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), Eq. (6). -/
def singleton (p : Z → ℝ) (hp : p ∈ lotterySimplex Z) : Menu Z :=
  ⟨{p}, singleton_nonempty _, isClosed_singleton, singleton_subset_iff.mpr hp⟩

/-- The uniform vector is a lottery when there is at least one prize.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), footnote 10. -/
theorem uniform_mem [Nonempty Z] : uniformLottery Z ∈ lotterySimplex Z := by
  refine ⟨fun _ => by unfold uniformLottery; positivity, ?_⟩
  have h : (Fintype.card Z : ℝ) ≠ 0 := by positivity
  simp [uniformLottery, h]

/-- The support equals the value at a maximizing lottery, and bounds every lottery in the menu.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), Appendix A, Lemma 6. -/
theorem support_attained (A : Menu Z) (u : Z → ℝ) :
    ∃ p ∈ A.carrier, supportFunction Z A.carrier u = payoff u p ∧
      ∀ q ∈ A.carrier, payoff u q ≤ payoff u p := by
  have hc : Continuous (payoff u) := by
    unfold payoff
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_apply i)
  obtain ⟨p, hp, hm⟩ := A.compact.exists_isMaxOn A.nonempty hc.continuousOn
  have hu : ∀ q ∈ A.carrier, payoff u q ≤ payoff u p := fun q hq => hm hq
  refine ⟨p, hp, ?_, hu⟩
  exact (show IsGreatest ((payoff u) '' A.carrier) (payoff u p) from
    ⟨mem_image_of_mem _ hp, by rintro _ ⟨q, hq, rfl⟩; exact hu q hq⟩).csSup_eq

/-- A family's support at a singleton is just the utility at its only lottery.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), Eq. (6). -/
theorem support_singleton (u p : Z → ℝ) : supportFunction Z {p} u = payoff u p := by
  simp [supportFunction, payoff]

/-- Support functions of lottery menus are continuous in the utility vector, on the whole space.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), Appendix A, Lemma 6.

In the coordinate sup norm, a lottery's weighted mean changes by at most the
maximum coordinate change. -/
theorem support_continuous (A : Menu Z) : Continuous (supportFunction Z A.carrier) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u w
  have hb (u w : Z → ℝ) :
      supportFunction Z A.carrier u - supportFunction Z A.carrier w ≤ ‖u - w‖ := by
    obtain ⟨p, hp, he, _⟩ := support_attained A u
    obtain ⟨q, _, hq, hmax⟩ := support_attained A w
    rw [he, hq]
    refine (sub_le_sub_left (hmax p hp) _).trans ?_
    have hs := A.subset_simplex hp
    calc
      payoff u p - payoff w p = ∑ i, (u i - w i) * p i := by
        simp only [payoff, sub_mul, Finset.sum_sub_distrib]
      _ ≤ ∑ i, ‖u - w‖ * p i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (norm_le_pi_norm (u - w) i)) (hs.1 i)
      _ = ‖u - w‖ := by rw [← Finset.mul_sum, hs.2, mul_one]
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  refine ⟨?_, hb u w⟩
  have h := hb w u
  rw [norm_sub_rev] at h
  linarith

/-- The mixture of two closed menus is a closed lottery menu for weights in `[0,1]`.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §2. -/
def mix (A B : Menu Z) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : Menu Z := by
  let f : (Z → ℝ) × (Z → ℝ) → (Z → ℝ) := fun p => t • p.1 + (1 - t) • p.2
  have hC : IsCompact (menuMixture Z A.carrier B.carrier t) := by
    have he : menuMixture Z A.carrier B.carrier t = f '' (A.carrier ×ˢ B.carrier) := by
      ext p
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [he]
    exact (A.compact.prod B.compact).image (by
      unfold f
      apply continuous_pi
      intro i
      change Continuous (fun p : (Z → ℝ) × (Z → ℝ) => t * p.1 i + (1-t) * p.2 i)
      exact (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
        (continuous_const.mul ((continuous_apply i).comp continuous_snd)))
  refine ⟨menuMixture Z A.carrier B.carrier t, ?_, hC.isClosed, ?_⟩
  · obtain ⟨a, ha⟩ := A.nonempty
    obtain ⟨b, hb⟩ := B.nonempty
    exact ⟨f (a, b), a, ha, b, hb, rfl⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' := A.subset_simplex ha
    have hb' := B.subset_simplex hb
    refine ⟨fun i => add_nonneg (mul_nonneg h₀ (ha'.1 i))
      (mul_nonneg (sub_nonneg.mpr h₁) (hb'.1 i)), ?_⟩
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, ha'.2, hb'.2]

/-- Utility is affine under lottery mixing.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §2.1. -/
theorem payoff_mix (u a b : Z → ℝ) (t : ℝ) :
    payoff u (fun i => t * a i + (1-t) * b i) = t * payoff u a + (1-t) * payoff u b := by
  unfold payoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The support value is affine in menu mixtures, even for nonconvex menus.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x),
Appendix A, Lemma 6(2) (p. 289) for convex menus. The discussion in Appendix A also notes that
convexification preserves the support function.

The extension to all compact menus is proved directly by separately attaining the two maxima
and mixing the maximizers. -/
theorem support_mix (A B : Menu Z) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (u : Z → ℝ) :
    supportFunction Z (mix A B t h₀ h₁).carrier u =
      t * supportFunction Z A.carrier u + (1-t) * supportFunction Z B.carrier u := by
  obtain ⟨a, ha, ha', hmaxA⟩ := support_attained A u
  obtain ⟨b, hb, hb', hmaxB⟩ := support_attained B u
  obtain ⟨p, hp, hp', hmaxP⟩ := support_attained (mix A B t h₀ h₁) u
  have hmix : (fun i => t * a i + (1-t) * b i) ∈ (mix A B t h₀ h₁).carrier := by
    change (fun i => t * a i + (1-t) * b i) ∈ menuMixture Z A.carrier B.carrier t
    exact ⟨a, ha, b, hb, rfl⟩
  change p ∈ menuMixture Z A.carrier B.carrier t at hp
  rw [ha', hb', hp']
  apply le_antisymm
  · obtain ⟨a', ha'', b', hb'', rfl⟩ := hp
    rw [payoff_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmaxA _ ha'') h₀)
      (mul_le_mul_of_nonneg_left (hmaxB _ hb'') (sub_nonneg.mpr h₁))
  · exact (payoff_mix u a b t).symm.le.trans (hmaxP _ hmix)

end MathlibExt.Economics.LotteryMenu
