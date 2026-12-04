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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.FinCases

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
into the first. Best-response sets are those of §2.2, after Definition 14.1. A finite nonempty
menu always has one (`Preference.choice_nonempty`). When `P i` is represented by a
real utility, these are exactly the best responses `StrategicGame.IsBestResponse` of the game whose
payoffs are the utilities of outcomes, and of the game whose costs are their negatives.

Changing one coordinate of a profile leaves the others alone, so an additively separable aggregate
changes by the difference in that coordinate's term; a change on a finite set of coordinates is the
sum of the coordinate differences. Expected utility is linear in the Bernoulli utility, so the
expectation of a weighted utilitarian welfare is the weighted sum of the individual expectations.
The weights are interpersonal scales: multiplying one person's utility by a positive constant leaves
that person's preference unchanged but can reverse the welfare ranking. Osborne and Rubinstein's
coalitional games with transferable payoff (§13.1) assume a common unit in which payoffs can be
added; ordinal preferences alone do not provide one.

The worked example (`OutcomeChoice.Example`) uses a single preference family `P` on allocations of
two indivisible goods to two people, with additive valuations (`FairDivision.Indivisible.value`).
In a claiming game each person claims a good; distinct claims are granted and a clash gives both
goods to person `0`. Person `1`'s best reply changes with person `0`'s claim and the game has no
pure Nash equilibrium. Among the allocations that give each person one good, the two people choose
differently; utilitarian welfare ranks them one way and, after tripling person `1`'s utility, the
other way, and a one-third/two-thirds lottery between them lies strictly between in both scales.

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

/-- A profile is a Nash equilibrium of `G` exactly when every coordinate is an outcome best
response. -/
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
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => g j (σ j)) (Finset.mem_univ i)
  rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  linarith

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

/-- **Expectation of a sum of utilities is the sum of the expectations.** -/
theorem expectedUtility_sum [Fintype X] (u : ι → X → ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (fun x => ∑ i, u i x) p = ∑ i, expectedUtility (u i) p := by
  simp only [expectedUtility, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Expected welfare is the weighted sum of individual expected utilities.** -/
theorem expectedUtility_welfare [Fintype X] (w : ι → ℝ) (u : ι → X → ℝ) (p : StdSimplex ℝ X) :
    expectedUtility (welfare w u) p = ∑ i, w i * expectedUtility (u i) p := by
  simp only [welfare, expectedUtility, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- With unit weights, welfare of an allocation is `FairDivision.Indivisible.socialWelfare`. -/
theorem welfare_one_value {γ : Type*} [Fintype γ] [DecidableEq ι] (v : ι → γ → ℝ) (A : γ → ι) :
    welfare (fun _ => 1) (fun i B => FairDivision.Indivisible.value v B i) A =
      FairDivision.Indivisible.socialWelfare v A := by
  simp [welfare, FairDivision.Indivisible.socialWelfare]

end Welfare

/-! ### Worked example: one preference family for a game and an allocation problem -/

namespace OutcomeChoice.Example

open FairDivision.Indivisible

/-- Additive valuations of two goods by two people: person `0` values good `0` at `3` and good `1`
at `1`; person `1` values good `0` at `2` and good `1` at `1`. -/
def val : Fin 2 → Fin 2 → ℝ :=
  ![![3, 1], ![2, 1]]

/-- An outcome is an allocation of the two goods: good `g` goes to person `A g`. -/
abbrev Alloc : Type :=
  Fin 2 → Fin 2

/-- Person `i`'s utility of an allocation: the additive value of `i`'s own bundle. -/
def util (i : Fin 2) (A : Alloc) : ℝ :=
  value val A i

/-- The preference family used in both domains: person `i` ranks allocations by `util i`. -/
def pref (i : Fin 2) : Preference Alloc :=
  ofUtility (util i)

theorem pref_represents (i : Fin 2) : (pref i).Represents (util i) :=
  represents_ofUtility _

theorem util_apply (i : Fin 2) (A : Alloc) :
    util i A = (if A 0 = i then val i 0 else 0) + (if A 1 = i then val i 1 else 0) := by
  simp [util, value, bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_two]

/-- Good `0` to person `0` and good `1` to person `1`. -/
def allocKeep : Alloc :=
  ![0, 1]

/-- Good `0` to person `1` and good `1` to person `0`. -/
def allocSwap : Alloc :=
  ![1, 0]

/-- Both goods to person `0`. -/
def allocClash : Alloc :=
  fun _ => 0

theorem util_allocKeep : util 0 allocKeep = 3 ∧ util 1 allocKeep = 1 := by
  simp [util_apply, allocKeep, val]

theorem util_allocSwap : util 0 allocSwap = 1 ∧ util 1 allocSwap = 2 := by
  simp [util_apply, allocSwap, val]

theorem util_allocClash : util 0 allocClash = 4 ∧ util 1 allocClash = 0 := by
  simp [util_apply, allocClash, val]
  norm_num

/-- The claiming rule: person `i` claims good `σ i`. Distinct claims are granted; when both claim
the same good, person `0` receives both goods. -/
def claimOutcome (σ : Fin 2 → Fin 2) : Alloc :=
  fun g => if σ 0 = σ 1 then 0 else if g = σ 0 then 0 else 1

/-- The claiming game: payoffs are the utilities of the claimed allocation. -/
def claimGame : StrategicGame (Fin 2) (fun _ => Fin 2) :=
  ofOutcome util claimOutcome fun _ => ⟨0⟩

theorem claimGame_isBestResponse_iff (i : Fin 2) (σ : Fin 2 → Fin 2) (s : Fin 2) :
    claimGame.IsBestResponse i σ s ↔ IsOutcomeBestResponse pref claimOutcome i σ s :=
  isBestResponse_iff_isOutcomeBestResponse pref_represents (fun _ _ => rfl) i σ s

private theorem fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Person `1`'s best reply avoids person `0`'s claim. -/
theorem bestResponses_one {σ : Fin 2 → Fin 2} {a : Fin 2} (h : σ 0 = a) :
    bestResponsesOn pref claimOutcome 1 σ Set.univ = {1 - a} := by
  rw [bestResponsesOn_eq_utilityChoice (pref_represents 1)]
  ext s
  simp only [utilityChoice, Set.mem_univ, true_and, forall_const, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases s with rfl | rfl <;>
    simp [util_apply, claimOutcome, h, val, Fin.forall_fin_two]

/-- Person `0`'s best reply matches person `1`'s claim. -/
theorem bestResponses_zero {σ : Fin 2 → Fin 2} {b : Fin 2} (h : σ 1 = b) :
    bestResponsesOn pref claimOutcome 0 σ Set.univ = {b} := by
  rw [bestResponsesOn_eq_utilityChoice (pref_represents 0)]
  ext s
  simp only [utilityChoice, Set.mem_univ, true_and, forall_const, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  rcases fin_two_cases b with rfl | rfl <;> rcases fin_two_cases s with rfl | rfl <;>
    simp [util_apply, claimOutcome, h, val, Fin.forall_fin_two]

/-- The claiming game has no pure Nash equilibrium. -/
theorem claimGame_not_isNash (σ : Fin 2 → Fin 2) : ¬ claimGame.IsNash σ := by
  rw [isNash_iff_forall_isOutcomeBestResponse pref_represents (fun _ _ => rfl)]
  intro hN
  have h0 := (isOutcomeBestResponse_iff_mem_bestResponsesOn _ _ _ _ _).1 (hN 0)
  have h1 := (isOutcomeBestResponse_iff_mem_bestResponsesOn _ _ _ _ _).1 (hN 1)
  rw [bestResponses_zero rfl, Set.mem_singleton_iff] at h0
  rw [bestResponses_one rfl, Set.mem_singleton_iff] at h1
  rcases fin_two_cases (σ 0) with h | h <;> rw [h] at h0 h1 <;> rw [h1] at h0 <;> simp at h0

/-- Feasible allocations when each person must receive exactly one good. -/
def oneEach : Set Alloc :=
  {A | ∀ i, (bundle A i).card = 1}

theorem oneEach_eq : oneEach = {allocKeep, allocSwap} := by
  ext A
  simp only [oneEach, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert A
  decide

/-- Interpersonal scales that triple person `1`'s utility. -/
def scale : Fin 2 → ℝ :=
  ![1, 3]

/-- A lottery giving `allocKeep` with probability `1/3` and `allocSwap` with probability `2/3`. -/
noncomputable def lottery : StdSimplex ℝ Alloc :=
  mix (1 / 3) (by norm_num) (by norm_num) (StdSimplex.single allocKeep)
    (StdSimplex.single allocSwap)

theorem expectedUtility_util_lottery :
    expectedUtility (util 0) lottery = 5 / 3 ∧ expectedUtility (util 1) lottery = 5 / 3 := by
  simp only [lottery, expectedUtility_mix, expectedUtility_single, util_allocKeep.1,
    util_allocKeep.2, util_allocSwap.1, util_allocSwap.2]
  constructor <;> norm_num

/-- **The two people choose differently from the feasible menu**, and person `0`'s overall best
allocation is infeasible. -/
theorem choice_oneEach :
    (pref 0).choice oneEach = {allocKeep} ∧ (pref 1).choice oneEach = {allocSwap} ∧
      allocClash ∉ oneEach ∧ ∀ A ∈ oneEach, util 0 A < util 0 allocClash := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(pref_represents 0).choice_eq_utilityChoice, oneEach_eq]
    ext A
    simp only [utilityChoice, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq, util_allocKeep.1, util_allocSwap.1]
    constructor
    · rintro ⟨rfl | rfl, h, -⟩
      · rfl
      · rw [util_allocSwap.1] at h
        norm_num at h
    · rintro rfl
      rw [util_allocKeep.1]
      norm_num
  · rw [(pref_represents 1).choice_eq_utilityChoice, oneEach_eq]
    ext A
    simp only [utilityChoice, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      forall_eq_or_imp, forall_eq, util_allocKeep.2, util_allocSwap.2]
    constructor
    · rintro ⟨rfl | rfl, -, h⟩
      · rw [util_allocKeep.2] at h
        norm_num at h
      · rfl
    · rintro rfl
      rw [util_allocSwap.2]
      norm_num
  · rw [oneEach_eq]
    decide
  · rw [oneEach_eq]
    rintro A (rfl | rfl) <;> norm_num [util_allocKeep.1, util_allocSwap.1, util_allocClash.1]

/-- **Welfare ranking reversal by interpersonal scale.** Both `util i` and `scale i * util i`
represent `pref i`, so no person's ranking changes. Unit-weight welfare ranks `allocSwap` below the
lottery and the lottery below `allocKeep`; with `scale`, the order is reversed. The expected
welfares are the weighted sums of individual expected utilities, `10/3` and `20/3`. -/
theorem welfare_ranking_reverses :
    (∀ i, (pref i).Represents (util i) ∧ (pref i).Represents fun A => scale i * util i A) ∧
      expectedUtility (welfare 1 util) lottery = 10 / 3 ∧
      expectedUtility (welfare scale util) lottery = 20 / 3 ∧
      welfare 1 util allocSwap < expectedUtility (welfare 1 util) lottery ∧
      expectedUtility (welfare 1 util) lottery < welfare 1 util allocKeep ∧
      welfare scale util allocKeep < expectedUtility (welfare scale util) lottery ∧
      expectedUtility (welfare scale util) lottery < welfare scale util allocSwap := by
  have hpos : ∀ i, 0 < scale i := by
    intro i
    rcases fin_two_cases i with rfl | rfl <;> norm_num [scale]
  have e1 : expectedUtility (welfare 1 util) lottery = 10 / 3 := by
    rw [expectedUtility_welfare, Fin.sum_univ_two, expectedUtility_util_lottery.1,
      expectedUtility_util_lottery.2]
    norm_num
  have e2 : expectedUtility (welfare scale util) lottery = 20 / 3 := by
    rw [expectedUtility_welfare, Fin.sum_univ_two, expectedUtility_util_lottery.1,
      expectedUtility_util_lottery.2]
    norm_num [scale]
  refine ⟨fun i => ⟨pref_represents i, (pref_represents i).const_mul (hpos i)⟩, e1, e2, ?_⟩
  simp only [e1, e2, welfare, Fin.sum_univ_two, util_allocKeep.1, util_allocKeep.2,
    util_allocSwap.1, util_allocSwap.2]
  norm_num [scale]

end OutcomeChoice.Example

end Preference

end MathlibExt.Economics
