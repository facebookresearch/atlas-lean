/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.OrdinalInvariance
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import MathlibExt.GameTheory.NormalForm
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
# Preferences over outcomes: best responses, profile changes and expected welfare

Players `ι` choose actions in sets `S i` that may differ from player to player; a profile is a
dependent function `σ : (i : ι) → S i`, and an outcome map `o : ((i : ι) → S i) → X` sends a
profile to an outcome. Each player `i` ranks outcomes by a `Preference X`, `P i`. Holding the
other coordinates of `σ` fixed, player `i`'s own actions inherit a preference by pulling `P i` back
along `t ↦ o (Function.update σ i t)`, and a best response is a greatest element of that pulled-back
preference on a menu of own actions. Osborne and Rubinstein (§2.1) define a strategic game by
preference relations on action profiles (Definition 11.1) and, right after it, by preferences on a
set of consequences reached through a function of the profile; the pullback turns the second form
into the first. Best-response sets are those of §2.2, after Definition 14.1. Every finite nonempty
menu contains a best response relative to that menu (`Preference.choice_nonempty`). On the full
menu of own actions, these choices are exactly `StrategicGame.IsBestResponse` when the game's
payoffs are the representing utilities of outcomes, or its costs are their negatives.

Changing one coordinate of a profile leaves the others alone, so an additively separable aggregate
changes by the difference in that coordinate's term; a change on a finite set of coordinates is the
sum of the coordinate differences. Expected utility is linear in the Bernoulli utility, so the
expectation of a weighted utilitarian welfare is the weighted sum of the individual expectations.
The weights are interpersonal scales: multiplying one person's utility by a positive constant leaves
that person's preference unchanged but can reverse the welfare ranking. Osborne and Rubinstein's
coalitional games with transferable payoff (§13.1) assume a common unit in which payoffs can be
added; ordinal preferences alone do not provide one.

Worked examples live in the mirrored test module `DomainsTest.Economics.Preference.OutcomeChoice`:
a two-good claiming game and allocation problem sharing one preference family, and a one-good
allocation between two competing people.

## Main definitions

* `Preference.comap`, `Preference.ofUtility`
* `Preference.bestResponsesOn`, `Preference.IsOutcomeBestResponse`
* `Preference.ofOutcome`, `Preference.welfare`

## Main results

* `Preference.bestResponsesOn_nonempty`, `Preference.exists_isOutcomeBestResponse`
* `Preference.isBestResponse_iff_isOutcomeBestResponse`,
  `Preference.isBestResponse_iff_mem_bestResponsesOn`,
  `Preference.isBestResponse_iff_isOutcomeBestResponse_of_cost`
* `Preference.sum_apply_update`, `Preference.sum_sub_sum_eq_sum_of_eqOn_compl`
* `Preference.expectedUtility_sum`, `Preference.expectedUtility_welfare`

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §2.1
  (Definition 11.1), §2.2 (best-response sets) and §13.1 (transferable payoff).
* J. Levin and P. Milgrom, *Introduction to Choice Theory*, Stanford Econ 202 notes (2004), §2
  and §4.
-/

namespace MathlibExt.Economics

open Function GameTheory ExpectedUtility Convexity

namespace Preference

/-! ### Pullback and utility-induced preferences -/

/-- The pullback of a preference `P` on `β` along `f : α → β`: `x ≿ y` exactly when
`f x ≿ f y` under `P`. Alternatives with the same image are indifferent. -/
def comap {α β : Type*} (P : Preference β) (f : α → β) : Preference α where
  R x y := P.R (f x) (f y)
  complete x y := P.complete (f x) (f y)
  trans h₁ h₂ := P.trans h₁ h₂

@[simp]
theorem comap_R {α β : Type*} (P : Preference β) (f : α → β) (x y : α) :
    (P.comap f).R x y ↔ P.R (f x) (f y) :=
  Iff.rfl

/-- A utility representing `P` composed with `f` represents the pullback of `P` along `f`. -/
theorem Represents.comap {α β : Type*} {P : Preference β} {u : β → ℝ} (hu : P.Represents u)
    (f : α → β) : (P.comap f).Represents (u ∘ f) :=
  fun x y => hu (f x) (f y)

/-- The preference represented by a real utility `u`: `x ≿ y` exactly when `u y ≤ u x`. -/
def ofUtility {α : Type*} (u : α → ℝ) : Preference α where
  R x y := u y ≤ u x
  complete x y := le_total (u y) (u x)
  trans h₁ h₂ := h₂.trans h₁

theorem represents_ofUtility {α : Type*} (u : α → ℝ) : (ofUtility u).Represents u :=
  fun _ _ => Iff.rfl

/-- Multiplying a representing utility by a positive constant gives another representation. -/
theorem Represents.const_mul {α : Type*} {P : Preference α} {u : α → ℝ} (hu : P.Represents u)
    {c : ℝ} (hc : 0 < c) : P.Represents (fun x => c * u x) :=
  hu.comp_strictMono (f := fun t => c * t) (strictMono_mul_left_of_pos hc)

/-! ### Best responses over outcomes -/

section BestResponse

variable {ι X : Type*} {S : ι → Type*} [DecidableEq ι]

/-- **Best responses on a menu of own actions.** Given preferences `P i` on outcomes, an outcome
map `o` on dependent profiles and a profile `σ`, the best responses of player `i` on the menu
`M ⊆ S i` are the greatest elements of `M` under the pullback of `P i` along
`t ↦ o (Function.update σ i t)` (Osborne–Rubinstein, §2.2). -/
def bestResponsesOn (P : ι → Preference X) (o : ((i : ι) → S i) → X) (i : ι)
    (σ : (i : ι) → S i) (M : Set (S i)) : Set (S i) :=
  ((P i).comap fun t => o (update σ i t)).choice M

/-- `s` is a best response of player `i` to `σ` in outcome terms: the outcome reached by playing
`s`, the other coordinates of `σ` held fixed, is at least as good under `P i` as the outcome reached
by any own action `t`. -/
def IsOutcomeBestResponse (P : ι → Preference X) (o : ((i : ι) → S i) → X) (i : ι)
    (σ : (i : ι) → S i) (s : S i) : Prop :=
  ∀ t : S i, (P i).R (o (update σ i s)) (o (update σ i t))

theorem isOutcomeBestResponse_iff_mem_bestResponsesOn (P : ι → Preference X)
    (o : ((i : ι) → S i) → X) (i : ι) (σ : (i : ι) → S i) (s : S i) :
    IsOutcomeBestResponse P o i σ s ↔ s ∈ bestResponsesOn P o i σ Set.univ := by
  simp [IsOutcomeBestResponse, bestResponsesOn, choice, PreferenceRelation.choice]

/-- **Finite nonempty menus attain a best response** (Levin–Milgrom, Proposition 1(1), applied to
the pulled-back preference). -/
theorem bestResponsesOn_nonempty (P : ι → Preference X) (o : ((i : ι) → S i) → X) (i : ι)
    (σ : (i : ι) → S i) {M : Set (S i)} (hfin : M.Finite) (hne : M.Nonempty) :
    (bestResponsesOn P o i σ M).Nonempty :=
  choice_nonempty _ hfin hne

/-- A player with finitely many actions, and at least one, has a best response to every profile. -/
theorem exists_isOutcomeBestResponse (P : ι → Preference X) (o : ((i : ι) → S i) → X) (i : ι)
    (σ : (i : ι) → S i) [Finite (S i)] [Nonempty (S i)] :
    ∃ s, IsOutcomeBestResponse P o i σ s := by
  obtain ⟨s, hs⟩ := bestResponsesOn_nonempty P o i σ Set.finite_univ Set.univ_nonempty
  exact ⟨s, (isOutcomeBestResponse_iff_mem_bestResponsesOn P o i σ s).2 hs⟩

/-- Under a representation of `P i`, best responses on a menu maximize the utility of the
reached outcome. -/
theorem bestResponsesOn_eq_utilityChoice {P : ι → Preference X} {u : X → ℝ} {i : ι}
    (hu : (P i).Represents u) (o : ((i : ι) → S i) → X) (σ : (i : ι) → S i) (M : Set (S i)) :
    bestResponsesOn P o i σ M = utilityChoice (fun t => u (o (update σ i t))) M :=
  (hu.comap _).choice_eq_utilityChoice M

/-- Best responses of `i` depend only on the other coordinates of the profile. -/
theorem bestResponsesOn_congr (P : ι → Preference X) (o : ((i : ι) → S i) → X) (i : ι)
    {σ τ : (i : ι) → S i} (h : ∀ j, j ≠ i → σ j = τ j) (M : Set (S i)) :
    bestResponsesOn P o i σ M = bestResponsesOn P o i τ M := by
  have hupd : ∀ t : S i, update σ i t = update τ i t := fun t => by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [update_of_ne hj, h j hj]
  simp only [bestResponsesOn, hupd]

/-- Replacing player `i`'s own action does not change `i`'s best responses. -/
theorem bestResponsesOn_update_self (P : ι → Preference X) (o : ((i : ι) → S i) → X) (i : ι)
    (σ : (i : ι) → S i) (a : S i) (M : Set (S i)) :
    bestResponsesOn P o i (update σ i a) M = bestResponsesOn P o i σ M :=
  bestResponsesOn_congr P o i (fun _ hj => update_of_ne hj a σ) M

/-! ### Bridge to strategic games -/

/-- The strategic game whose payoff to `i` at `σ` is the utility `u i` of the outcome `o σ`. -/
def ofOutcome (u : ι → X → ℝ) (o : ((i : ι) → S i) → X) (h : ∀ i, Nonempty (S i)) :
    StrategicGame ι S where
  payoff i σ := u i (o σ)
  strategy_nonempty := h

/-- **Best responses of a strategic game are outcome best responses.** If each `u i` represents
`P i` and the payoffs of `G` are the utilities of outcomes, then `G.IsBestResponse` is
`IsOutcomeBestResponse` for `P`. -/
theorem isBestResponse_iff_isOutcomeBestResponse {G : StrategicGame ι S}
    {P : ι → Preference X} {u : ι → X → ℝ} {o : ((i : ι) → S i) → X}
    (hu : ∀ i, (P i).Represents (u i)) (hG : ∀ i σ, G.payoff i σ = u i (o σ)) (i : ι)
    (σ : (i : ι) → S i) (s : S i) :
    G.IsBestResponse i σ s ↔ IsOutcomeBestResponse P o i σ s := by
  simp only [StrategicGame.IsBestResponse, IsOutcomeBestResponse, hG]
  exact forall_congr' fun t => (hu i _ _).symm

/-- **Best responses of a strategic game are choices from the pulled-back preference.** Under the
hypotheses of `isBestResponse_iff_isOutcomeBestResponse`, `s` is a best response of `i` to `σ` in
`G` exactly when `s` is a greatest element of all of `S i` under the pullback of `P i` along
`t ↦ o (Function.update σ i t)`. -/
theorem isBestResponse_iff_mem_bestResponsesOn {G : StrategicGame ι S}
    {P : ι → Preference X} {u : ι → X → ℝ} {o : ((i : ι) → S i) → X}
    (hu : ∀ i, (P i).Represents (u i)) (hG : ∀ i σ, G.payoff i σ = u i (o σ)) (i : ι)
    (σ : (i : ι) → S i) (s : S i) :
    G.IsBestResponse i σ s ↔ s ∈ bestResponsesOn P o i σ Set.univ :=
  (isBestResponse_iff_isOutcomeBestResponse hu hG i σ s).trans
    (isOutcomeBestResponse_iff_mem_bestResponsesOn P o i σ s)

/-- Suppose `u i` represents player `i`'s preference `P i` for every player, and
`G.payoff i τ = u i (o τ)` for every player and profile `τ`. Then `σ` is a Nash equilibrium of
`G` if and only if each `σ i` is an outcome best response among all of player `i`'s actions. -/
theorem isNash_iff_forall_isOutcomeBestResponse {G : StrategicGame ι S}
    {P : ι → Preference X} {u : ι → X → ℝ} {o : ((i : ι) → S i) → X}
    (hu : ∀ i, (P i).Represents (u i)) (hG : ∀ i σ, G.payoff i σ = u i (o σ))
    (σ : (i : ι) → S i) :
    G.IsNash σ ↔ ∀ i, IsOutcomeBestResponse P o i σ (σ i) :=
  forall_congr' fun i => isBestResponse_iff_isOutcomeBestResponse hu hG i σ (σ i)

/-- In the cost view (`StrategicGame.cost`), a best response minimizes the deviator's cost. -/
theorem isBestResponse_iff_cost_le (G : StrategicGame ι S) (i : ι) (σ : (i : ι) → S i)
    (s : S i) :
    G.IsBestResponse i σ s ↔ ∀ t, G.cost i (update σ i s) ≤ G.cost i (update σ i t) := by
  simp only [StrategicGame.IsBestResponse, StrategicGame.cost_eq, neg_le_neg_iff]

/-- **Cost-view bridge.** If the cost to `i` is `k i` of the outcome and `x ↦ -k i x` represents
`P i`, then `G.IsBestResponse` is `IsOutcomeBestResponse` for `P`. -/
theorem isBestResponse_iff_isOutcomeBestResponse_of_cost {G : StrategicGame ι S}
    {P : ι → Preference X} {k : ι → X → ℝ} {o : ((i : ι) → S i) → X}
    (hk : ∀ i, (P i).Represents fun x => -k i x) (hG : ∀ i σ, G.cost i σ = k i (o σ))
    (i : ι) (σ : (i : ι) → S i) (s : S i) :
    G.IsBestResponse i σ s ↔ IsOutcomeBestResponse P o i σ s :=
  isBestResponse_iff_isOutcomeBestResponse (u := fun i x => -k i x) hk
    (fun i σ => by rw [← hG, StrategicGame.cost_eq, neg_neg]) i σ s

end BestResponse

/-! ### Changing coordinates of a profile -/

section ProfileChange

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]

/-- **One-coordinate change of an additive aggregate.** Changing coordinate `i` of `σ` to `t`
changes `∑ j, g j (σ j)` by exactly `g i t - g i (σ i)`; the other terms are unchanged. This uses
`Finset.sum_update_of_mem`. The aggregate is a chosen sum of coordinate terms; no payoff of a game
is assumed separable. -/
theorem sum_apply_update (g : ∀ j, S j → ℝ) (σ : (i : ι) → S i) (i : ι) (t : S i) :
    ∑ j, g j (update σ i t j) = ∑ j, g j (σ j) - g i (σ i) + g i t := by
  have hfun : (fun j => g j (update σ i t j)) = update (fun j => g j (σ j)) i (g i t) :=
    funext fun j => apply_update g σ i t j
  rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ (fun j => g j (σ j)) (Finset.mem_univ i),
    add_sub_cancel_left, add_comm]

omit [DecidableEq ι] in
/-- **Finite change of an additive aggregate.** If `τ` agrees with `σ` outside the finite set `D`
of coordinates, the aggregate changes by the sum over `D` of the coordinate differences. -/
theorem sum_sub_sum_eq_sum_of_eqOn_compl (g : ∀ j, S j → ℝ) {σ τ : (i : ι) → S i}
    (D : Finset ι) (h : ∀ j, j ∉ D → σ j = τ j) :
    ∑ j, g j (τ j) - ∑ j, g j (σ j) = ∑ j ∈ D, (g j (τ j) - g j (σ j)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (Finset.subset_univ D) fun j _ hj => ?_).symm
  rw [h j hj, sub_self]

end ProfileChange

/-! ### Expected welfare -/

section Welfare

variable {ι X : Type*} [Fintype ι]

/-- Weighted utilitarian welfare `∑ i, w i * u i x` of the outcome `x`. The weights `w` are
interpersonal scales: they are not determined by the individual preferences. -/
def welfare (w : ι → ℝ) (u : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i * u i x

/-- For finite player and outcome types, the expectation of the sum of the players' utilities
is the sum of their expectations under the same lottery. -/
theorem expectedUtility_sum [Fintype X] (u : ι → X → ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (fun x => ∑ i, u i x) p = ∑ i, expectedUtility (u i) p := by
  simp only [expectedUtility, Finset.mul_sum]
  exact Finset.sum_comm

/-- For finite player and outcome types and arbitrary real weights, expected welfare equals
`∑ i, w i * expectedUtility (u i) p`. Positivity is not required for this identity. -/
theorem expectedUtility_welfare [Fintype X] (w : ι → ℝ) (u : ι → X → ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (welfare w u) p = ∑ i, w i * expectedUtility (u i) p := by
  simp only [welfare, expectedUtility, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- For an allocation of finitely many goods to finitely many players, take each player's
utility to be the additive value of their own bundle under `v`. With unit weights this welfare
is `FairDivision.Indivisible.socialWelfare v A` for the same valuations and allocation. -/
theorem welfare_one_value {γ : Type*} [Fintype γ] [DecidableEq ι] (v : ι → γ → ℝ) (A : γ → ι) :
    welfare (fun _ => 1) (fun i B => FairDivision.Indivisible.value v B i) A =
      FairDivision.Indivisible.socialWelfare v A := by
  simp [welfare, FairDivision.Indivisible.socialWelfare]

end Welfare


end Preference

end MathlibExt.Economics
