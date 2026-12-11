/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingCycleStrategyproof
public import MathlibExt.GameTheory.Matching.TradingCycleCore
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith

/-! Characterization of the strict core under strict housing preferences.
Use the first leaving round that separates an allocation from TTC. -/
public section

namespace MathlibExt.GameTheory.Matching.HousingMarket
variable {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)

private theorem trade_permutes_prefix (k : ℕ) :
    Set.BijOn M.ttcTrade {i | M.ttcRound i ≤ k} {i | M.ttcRound i ≤ k} := by
  refine ⟨fun i hi => (show M.ttcRound (M.ttcTrade i) ≤ k by rw [M.ttcRound_ttcTrade]; exact hi),
    M.ttcTrade_bijective.1.injOn, ?_⟩
  intro j hj
  obtain ⟨i, rfl⟩ := M.ttcTrade_bijective.surjective j
  exact ⟨i, (show M.ttcRound i ≤ k by rw [← M.ttcRound_ttcTrade i]; exact hj), rfl⟩

/-- Every allocation immune to weak domination coincides with TTC. Unlike the notion of
Shapley–Scarf weak core, this core is a singleton under strict preferences.
Source: Roth and Postlewaite (1977), Theorem 2. -/
theorem eq_ttcAllocation_of_mem_strictCore {v : A ≃ H} (hv : v ∈ M.strictCore) :
    v = M.ttcAllocation := by
  classical
  by_contra ne
  have dif : ∃ n, ∃ i, M.ttcRound i = n ∧ v i ≠ M.ttcAllocation i := by
    by_contra! H
    exact ne (Equiv.ext fun i => H _ i rfl)
  let k := Nat.find dif
  obtain ⟨i,hi,hvne⟩ := Nat.find_spec dif
  have before (j : A) (hj : M.ttcRound j < k) : v j = M.ttcAllocation j := by
    by_contra en
    exact (Nat.find_min dif hj) ⟨j,rfl,en⟩
  have available (j : A) (hj : M.ttcRound j = k) : M.endowment.symm (v j) ∈ M.ttcRemaining k := by
    apply M.mem_ttcRemaining_of_le_ttcRound
    by_contra! early
    obtain ⟨b,hb⟩ := M.ttcTrade_bijective.surjective (M.endowment.symm (v j))
    have earlier : M.ttcRound b < k := by rw [← M.ttcRound_ttcTrade b,hb]; exact early
    have val : v b = v j := by
      rw [before b earlier,M.ttcAllocation_apply];change M.endowment (M.ttcTrade b) = v j
      rw [hb,M.endowment.apply_symm_apply]
    have eq := v.injective val
    exact (by omega : M.ttcRound b ≠ M.ttcRound j) (congrArg M.ttcRound eq)
  let _ := Fintype.ofFinite A
  let S := {j : A | M.ttcRound j ≤ k}.toFinset
  have mem (j : A) : j ∈ S ↔ M.ttcRound j ≤ k := Set.mem_toFinset
  have bi : Set.BijOn M.ttcTrade (S : Set A) (S : Set A) := by
    simpa only [S,Set.coe_toFinset] using M.trade_permutes_prefix k
  let e : Equiv.Perm S := Equiv.ofBijective _ bi.bijective
  have value (j : S) : M.endowment (e j) = M.ttcAllocation j := (M.ttcAllocation_apply _).symm
  have strict (j : A) (hj : M.ttcRound j = k) (hne : v j ≠ M.ttcAllocation j) :
      (M.pref j).lt (M.ttcAllocation j) (v j) := by
    have mem' := available j hj
    rw [← hj] at mem'
    have uneq : M.endowment.symm (v j) ≠ M.ttcTrade j := by
      intro eq
      apply hne
      rw [M.ttcAllocation_apply];change v j = M.endowment (M.ttcTrade j)
      rw [←eq,M.endowment.apply_symm_apply]
    simpa only [M.ttcAllocation_apply,M.endowment.apply_symm_apply] using
        (M.ttcAssign_best j mem' uneq).1
  apply hv S
  have hi' : i ∈ S := (mem _).mpr (by omega)
  refine ⟨⟨i,hi'⟩, e, fun j => ?_, ⟨⟨i,hi'⟩,?_⟩⟩
  · rw [value]
    by_cases eq : v j = M.ttcAllocation j
    · exact Or.inl eq.symm
    · have le := (mem _).mp j.property
      exact Or.inr (strict j (le_antisymm le (le_of_not_gt fun h => eq (before j h))) eq)
  · rw [value]; exact strict i hi hvne

/-! ## Competitive support and price comparisons

A common translation changes no budget comparison. We use real prices for those comparisons,
and construct strictly positive integral supporting prices.
-/

open Finset Function Set Relation

/-- **Budget support for a housing allocation.** Each agent receives an affordable house and
no house strictly preferred to that assignment is affordable. The budget is the price of the
agent's original house. Market clearing is expressed by the allocation being a bijection.

Source: A. E. Roth and A. Postlewaite, *Weak versus strong domination in a market with
indivisible goods*, [§3, pp. 133–134](https://stanford.edu/~alroth/papers/RothPostlewaite.JME1977.pdf#page=3),
for competitive support with nonnegative nonzero prices and equal initial and final wealth.
Here the budget comparisons need no price normalization. -/
@[expose] def BudgetSupports (x : A ≃ H) (p : H → ℝ) : Prop :=
  ∀ i, p (x i) ≤ p (M.endowment i) ∧
    ∀ h, p h ≤ p (M.endowment i) → ¬ (M.pref i).lt h (x i)

/-- **Market clearing exhausts every endowment budget.** Prices support a bijective allocation
exactly when every agent's final house costs as much as its original house and every strictly
preferred house costs strictly more. Budget slack at even one agent is impossible.

Source: Roth and Postlewaite, *Weak versus strong domination in a market with indivisible
goods*, [§3, pp. 133–134](https://stanford.edu/~alroth/papers/RothPostlewaite.JME1977.pdf#page=3),
for the equal-wealth and strict-price conditions. Their equivalence with affordability at
arbitrary real prices is proved here. -/
theorem budgetSupports_iff (x : A ≃ H) (p : H → ℝ) : M.BudgetSupports x p ↔
    (∀ i, p (x i) = p (M.endowment i)) ∧
      ∀ i h, (M.pref i).lt h (x i) → p (M.endowment i) < p h := by
  constructor
  · intro hs; constructor
    · classical
      let _ := Fintype.ofFinite A
      let _ := Fintype.ofEquiv A M.endowment
      have eq : (∑ i, p (x i)) = ∑ i, p (M.endowment i) :=
        (x.sum_comp p).trans (M.endowment.sum_comp p).symm
      exact fun i ↦ (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ (hs j).1)).mp eq i (Finset.mem_univ i)
    · intro i h better; exact lt_of_not_ge (fun le ↦ (hs i).2 h le better)
  · rintro ⟨eq, ht⟩ i
    exact ⟨(eq i).le, fun h le better ↦ (ht i h better).not_ge le⟩

private theorem core_of_support {x : A ≃ H} {p : H → ℝ} (h : M.BudgetSupports x p) :
    x ∈ M.strictCore := by
  classical
  obtain ⟨balance, better⟩ := (M.budgetSupports_iff x p).mp h
  rintro S ⟨_, σ, weak, i, strict⟩
  have le (j : S) : p (M.endowment j.val) ≤ p (M.endowment (σ j).val) := by
    rcases weak j with eq | pref
    · rw [eq, balance]
    · exact (better _ _ pref).le
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ ↦ le j)).mp
    (Equiv.sum_comp σ (fun j : S ↦ p (M.endowment j.val))).symm
  exact (better i _ strict).ne (eq i (Finset.mem_univ i))

/-- **Prices decreasing by trading round.** A house whose owner leaves in round $k$ of
simultaneous top trading cycles is priced at $R-k$, where $R$ is the number of rounds and
rounds are counted from zero.

Source: L. Shapley and H. Scarf, *On Cores and Indivisibility*,
[§6, pp. 30–31](https://rohitvaish.in/data/Papers/%5BShapley,Scarf%5D%20On%20Cores%20and%20Indivisibility.pdf#page=8),
credit Gale with the construction of supporting prices decreasing by cycle removal and allow
disjoint cycles available at the same stage to have equal prices. The choice $R-k$ for each
simultaneous round is made here. -/
@[expose] noncomputable def roundPrice (h : H) : ℕ := M.ttcRounds - M.ttcRound (M.endowment.symm h)

/-- **Top trading cycles gives the unique competitive allocation.** In a finite housing market
with strict preferences the positive round prices support the TTC allocation. Any allocation
supported by prices belongs to the strict core and equals TTC; conversely TTC admits strictly
positive prices. Uniqueness is of the allocation, not of the supporting prices.

Sources:
- L. Shapley and H. Scarf, *On Cores and Indivisibility*,
  [§6, pp. 30–31](https://rohitvaish.in/data/Papers/%5BShapley,Scarf%5D%20On%20Cores%20and%20Indivisibility.pdf#page=8),
  for Gale's construction of competitive support. Support by the specified positive integer
  round prices is proved here.
- A. E. Roth and A. Postlewaite, *Weak versus strong domination in a market with indivisible
  goods*, [§3, Theorem 2, pp. 135–136](https://stanford.edu/~alroth/papers/RothPostlewaite.JME1977.pdf#page=5),
  for uniqueness of the competitive allocation and its identification with the strict core
  under strict preferences. -/
theorem ttc_unique_competitive (x : A ≃ H) :
    (∀ h, 0 < M.roundPrice h) ∧ M.BudgetSupports M.ttcAllocation (fun h ↦ (M.roundPrice h : ℝ)) ∧
    (∀ p, M.BudgetSupports x p → x ∈ M.strictCore) ∧
    ((∃ p : H → ℝ, M.BudgetSupports x p) ↔ x = M.ttcAllocation) := by
  have atOwner (i : A) : M.roundPrice (M.endowment i) = M.ttcRounds - M.ttcRound i := by
    simp [roundPrice]
  have supp : M.BudgetSupports M.ttcAllocation (fun h ↦ (M.roundPrice h : ℝ)) := by
    apply (M.budgetSupports_iff ..).mpr; constructor
    · intro i; rw [M.ttcAllocation_apply]
      change (M.roundPrice (M.endowment (M.ttcTrade i)) : ℝ) = _
      rw [atOwner, atOwner, M.ttcRound_ttcTrade]
    · intro i h pref; obtain ⟨j, rfl⟩ := M.endowment.surjective h
      have lt := M.round_lt_of_improvement pref; have bound := M.ttcRound_lt_ttcRounds i
      simp only [atOwner, Nat.cast_lt]; omega
  refine ⟨fun h ↦ Nat.sub_pos_of_lt (M.ttcRound_lt_ttcRounds (M.endowment.symm h)), supp,
    fun _ ↦ core_of_support M, ?_⟩
  constructor
  · rintro ⟨p, hp⟩; exact M.eq_ttcAllocation_of_mem_strictCore (core_of_support M hp)
  · rintro rfl; exact ⟨_, supp⟩

/-- **Price-comparison paths on original owners.** For a candidate allocation, join each agent
in both directions to the owner of its assigned house. Also draw an arc from the agent to
the owner of each strictly preferred house. Price reachability allows zero or more such steps.
Trade steps enforce equal prices; preference steps require a strict price increase.

Source: Roth and Postlewaite, *Weak versus strong domination in a market with indivisible
goods*, [§3, pp. 133–134](https://stanford.edu/~alroth/papers/RothPostlewaite.JME1977.pdf#page=3),
for the two equilibrium conditions. The comparison graph is defined here. -/
@[expose] def PriceReach (x : A ≃ H) : A → A → Prop := ReflTransGen (fun i j ↦
  x i = M.endowment j ∨ x j = M.endowment i ∨ (M.pref i).lt (M.endowment j) (x i))

private theorem monotone_path {x : A ≃ H} {p : H → ℝ} (hs : M.BudgetSupports x p)
    {i j : A} (path : M.PriceReach x i j) : p (M.endowment i) ≤ p (M.endowment j) := by
  obtain ⟨bal, best⟩ := (M.budgetSupports_iff ..).mp hs
  have steps : ∀ i j, (x i = M.endowment j ∨ x j = M.endowment i ∨
      (M.pref i).lt (M.endowment j) (x i)) → p (M.endowment i) ≤ p (M.endowment j) := by
    rintro i j (e | e | pref)
    · rw [← e, bal]
    · rw [← e, bal]
    · exact (best _ _ pref).le
  simpa only [Relation.reflTransGen_eq_self] using path.lift (fun i ↦ p (M.endowment i))
    (p := (· ≤ ·)) steps

private def ancestors (x : A ≃ H) (j : A) : Set A := {i | M.PriceReach x i j}

private theorem ancestor_le {x : A ≃ H} {i j : A} (h : M.PriceReach x i j) :
    ancestors M x i ⊆ ancestors M x j := fun _ hk ↦ hk.trans h

private theorem ancestor_lt {x : A ≃ H} {i j : A} (h : M.PriceReach x i j)
    (nr : ¬ M.PriceReach x j i) : (ancestors M x i).ncard < (ancestors M x j).ncard := by
  apply Set.ncard_lt_ncard ((show ancestors M x i ⊂ ancestors M x j from ⟨ancestor_le M h, ?_⟩))
  exact fun sub ↦ nr (sub (show j ∈ ancestors M x j from .refl))

private theorem support_from_paths (x : A ≃ H) (q : A → ℝ)
    (weak : ∀ i j, M.PriceReach x i j → q i ≤ q j)
    (strict : ∀ i j, (M.pref i).lt (M.endowment j) (x i) → q i < q j) :
    M.BudgetSupports x (fun h ↦ q (M.endowment.symm h)) := by
  apply (M.budgetSupports_iff ..).mpr; constructor
  · intro i; let j := M.endowment.symm (x i)
    have e : x i = M.endowment j := (M.endowment.apply_symm_apply _).symm
    simp only [Equiv.symm_apply_apply]
    exact le_antisymm (weak j i (.single (.inr (.inl e)))) (weak i j (.single (.inl e)))
  · intro i h ht; obtain ⟨j, rfl⟩ := M.endowment.surjective h
    simpa only [Equiv.symm_apply_apply] using strict i j ht

/-- **A forbidden-cycle test for competitive support.** An allocation admits supporting prices
exactly when no arc representing strict preference can be followed by a comparison path back
to its starting agent. When the test passes, pricing a house by the number of owners that
can reach its owner gives positive integer prices, none exceeding the number of agents.

Source: Roth and Postlewaite, *Weak versus strong domination in a market with indivisible
goods*, [§3, pp. 133–134](https://stanford.edu/~alroth/papers/RothPostlewaite.JME1977.pdf#page=3),
for equal wealth and the strict-price inequalities. The mixed-cycle criterion and the
predecessor-count price certificate are not stated there and are proved here. -/
theorem competitive_iff_no_price_cycle (x : A ≃ H) :
    let ok := ∀ i j, (M.pref i).lt (M.endowment j) (x i) → ¬ M.PriceReach x j i
    let q := fun h ↦ {k | M.PriceReach x k (M.endowment.symm h)}.ncard
    ((∃ p, M.BudgetSupports x p) ↔ ok) ∧
    (ok → M.BudgetSupports x (fun h ↦ (q h : ℝ))) ∧ ∀ h, 0 < q h ∧ q h ≤ Nat.card A := by
  intro ok q
  have priced (pass : ok) : M.BudgetSupports x (fun h ↦ (q h : ℝ)) := by
    apply support_from_paths M x (fun i ↦ ((ancestors M x i).ncard : ℝ))
    · intro i j p; exact_mod_cast Set.ncard_le_ncard (ancestor_le M p)
    · intro i j pref; exact_mod_cast ancestor_lt M (.single (.inr (.inr pref))) (pass i j pref)
  refine ⟨⟨?_, fun pass ↦ ⟨_, priced pass⟩⟩, priced, ?_⟩
  · rintro ⟨p, hp⟩ i j pref back
    exact ((M.budgetSupports_iff ..).mp hp |>.2 i _ pref).not_ge (monotone_path M hp back)
  · intro h
    exact ⟨(Set.ncard_pos (Set.toFinite _)).mpr ⟨_, ReflTransGen.refl⟩, Set.ncard_le_card _⟩

/-- **Which price comparisons are forced?** For an allocation that admits supporting prices,
owner $i$'s endowment is no more expensive than owner $j$'s in every supporting price system
exactly when there is a comparison path from $i$ to $j$.

Source: Roth and Postlewaite, *Weak versus strong domination in a market with indivisible
goods*, [§3, pp. 133–134](https://stanford.edu/~alroth/papers/RothPostlewaite.JME1977.pdf#page=3),
for the budget and preference constraints only. The universal comparison is proved here. -/
theorem forced_housing_price_iff {x : A ≃ H} (support : ∃ p, M.BudgetSupports x p) (i j : A) :
    (∀ p, M.BudgetSupports x p → p (M.endowment i) ≤ p (M.endowment j)) ↔ M.PriceReach x i j := by
  classical
  refine ⟨?_, fun path p hp ↦ monotone_path M hp path⟩
  intro forced; by_contra noPath
  obtain ⟨p, hp⟩ := support
  let Δ := max 0 (p (M.endowment j) - p (M.endowment i)) + 1
  have pos : 0 ≤ Δ := by dsimp [Δ]; linarith [le_max_left 0 (p (M.endowment j) - p (M.endowment i))]
  let bump := fun k ↦ if M.PriceReach x i k then Δ else 0
  have mono {k l : A} (h : M.PriceReach x k l) : bump k ≤ bump l := by
    by_cases reach : M.PriceReach x i k
    · have yes : M.PriceReach x i l := reach.trans h
      simp [bump, reach, yes]
    · dsimp [bump]; split <;> split <;> simp_all
  let q := fun k ↦ p (M.endowment k) + bump k
  have supp := support_from_paths M x q (fun _ _ h ↦ add_le_add (monotone_path M hp h) (mono h))
    (fun k l better ↦ add_lt_add_of_lt_of_le (((M.budgetSupports_iff ..).mp hp).2 k _ better)
      (mono (.single (.inr (.inr better)))))
  have bad := forced _ supp
  simp only [Equiv.symm_apply_apply, q, bump, show M.PriceReach x i i from .refl, ite_true,
    noPath, ite_false, add_zero] at bad
  dsimp [Δ] at bad; linarith [le_max_right 0 (p (M.endowment j) - p (M.endowment i))]


/-- **Incomparable price components can trade at either relative price or at a tie.** If a
housing allocation admits supporting prices and neither of two original owners is reachable
from the other in its comparison graph, there are supporting prices with the first house
cheaper, equally priced, and dearer. Thus a tie between such houses is optional, not forced.

Source: Roth and Postlewaite, *Weak versus strong domination in a market with indivisible
goods*, [§3, pp. 133–134](https://stanford.edu/~alroth/papers/RothPostlewaite.JME1977.pdf#page=3),
for the competitive budget conditions. The three-way price flexibility is proved here. -/
theorem incomparable_price_choices {x : A ≃ H} (existsP : ∃ p, M.BudgetSupports x p)
    {i j : A} (hij : ¬ M.PriceReach x i j) (hji : ¬ M.PriceReach x j i) :
    (∃ p, M.BudgetSupports x p ∧ p (M.endowment i) < p (M.endowment j)) ∧
    (∃ p, M.BudgetSupports x p ∧ p (M.endowment i) = p (M.endowment j)) ∧
    (∃ p, M.BudgetSupports x p ∧ p (M.endowment j) < p (M.endowment i)) := by
  have reverse {a b} (unforced : ¬ M.PriceReach x a b) :
      ∃ p, M.BudgetSupports x p ∧ p (M.endowment b) < p (M.endowment a) := by
    by_contra! bad; exact unforced ((M.forced_housing_price_iff existsP a b).mp bad)
  obtain ⟨p, hp, pi⟩ := reverse hij
  obtain ⟨q, hq, qj⟩ := reverse hji
  let tie := fun h ↦ max (p h - p (M.endowment i)) (q h - q (M.endowment j))
  obtain ⟨pb, ps⟩ := (M.budgetSupports_iff ..).mp hp
  obtain ⟨qb, qs⟩ := (M.budgetSupports_iff ..).mp hq
  refine ⟨⟨q, hq, qj⟩, ⟨tie, (M.budgetSupports_iff ..).mpr ⟨?_, ?_⟩, ?_⟩, ⟨p, hp, pi⟩⟩
  · intro k; simp [tie, pb, qb]
  · intro k h better; exact max_lt_max (sub_lt_sub_right (ps k h better) _)
      (sub_lt_sub_right (qs k h better) _)
  · simp only [tie, sub_self]; rw [max_eq_left (by linarith), max_eq_right (by linarith)]

private theorem dear_leaves {p : H → ℝ} (hp : M.BudgetSupports M.ttcAllocation p)
    {k : ℕ} {i : A} (present : i ∈ M.ttcRemaining k)
    (maximal : ∀ j ∈ M.ttcRemaining k, p (M.endowment j) ≤ p (M.endowment i)) :
    i ∈ M.topCycleAgents (M.ttcRemaining k) := by
  let P := fun j ↦ p (M.endowment j)
  let R := M.ttcRemaining k
  have eqP (j : A) : P (M.ttcTrade j) = P j := by
    have eq := ((M.budgetSupports_iff ..).mp hp).1 j; rw [M.ttcAllocation_apply] at eq; exact eq
  have remains {j} (h : j ∈ R) : M.ttcTrade j ∈ R := M.mem_ttcRemaining_of_le_ttcRound
    ((M.ttcRound_ttcTrade j).symm ▸ M.le_ttcRound_of_mem_ttcRemaining h)
  have same (j : A) (hR : j ∈ R) (hj : P j = P i) : M.topOwner R j = M.ttcTrade j := by
    apply M.topOwner_eq j (remains hR); intro b hb ne
    have unequal : M.endowment (M.ttcTrade j) ≠ M.endowment b :=
      fun eq ↦ ne (M.endowment.injective eq).symm
    rcases (M.pref j).total unequal with good | bad
    · exact good
    · have unaff := (hp j).2 (M.endowment b) (show P b ≤ P j from hj ▸ maximal b hb)
      rw [M.ttcAllocation_apply] at unaff; exact (unaff bad).elim
  let S := {j | j ∈ R ∧ P j = P i}
  have maps : MapsTo M.ttcTrade S S := fun j hj ↦ ⟨remains hj.1, (eqP j).trans hj.2⟩
  let f := maps.restrict M.ttcTrade S S
  have inj : Injective f := maps.restrict_inj.mpr M.ttcTrade_bijective.injective.injOn
  have semi : Semiconj (fun j : S ↦ j.val) f (M.topOwner R) := fun j ↦
    (same _ j.property.1 j.property.2).symm
  exact M.mem_topCycleAgents_iff'.mpr ⟨present,
    semi.mapsTo_periodicPts (inj.mem_periodicPts (⟨i, present, rfl⟩ : S))⟩

private def dearer (p : H → ℝ) (i : A) : Set ℝ := {z ∈ range p | p (M.endowment i) < z}

private theorem remaining_rank {p : H → ℝ} (hp : M.BudgetSupports M.ttcAllocation p) (k : ℕ) :
    ∀ i ∈ M.ttcRemaining k, k ≤ (dearer M p i).ncard := by
  let _ := Finite.of_equiv A M.endowment
  induction k with
  | zero => exact fun _ _ ↦ Nat.zero_le _
  | succ k ih =>
    intro i hi; rw [M.ttcRemaining_succ] at hi
    obtain ⟨hi, stays⟩ := hi
    obtain ⟨j, hj, lt⟩ : ∃ j ∈ M.ttcRemaining k, p (M.endowment i) < p (M.endowment j) := by
      by_contra! h; exact stays (dear_leaves M hp hi h)
    have inc : dearer M p j ⊂ dearer M p i := by
      refine ⟨fun z hz ↦ ⟨hz.1, lt.trans hz.2⟩, ?_⟩
      intro sub; have absurd := sub (show p (M.endowment j) ∈ dearer M p i from ⟨⟨_, rfl⟩, lt⟩)
      exact lt_irrefl _ absurd.2
    exact Nat.succ_le_of_lt ((ih j hj).trans_lt (Set.ncard_lt_ncard inc
      ((Set.finite_range p).subset (fun _ h ↦ h.1))))

private theorem round_occurs (k : ℕ) (h : k < M.ttcRounds) : ∃ i, M.ttcRound i = k := by
  obtain ⟨i, hi⟩ := M.topCycleAgents_nonempty (M.ttcRemaining_nonempty_of_lt_ttcRounds h)
  exact ⟨i, M.ttcRound_eq_of_mem_topCycleAgents hi⟩

/-- **Fewest competitive price levels.** If there are $R$ simultaneous TTC rounds, every
supporting price system uses at least $R$ distinct prices, and the positive integer round
prices use exactly $R$. Pointwise, an agent leaving in round $k$ has at least $k$ distinct
prices strictly above the price of its endowment. All those bounds are attained at once by
the round prices. Prices need not distinguish different cycles leaving in the same round.

Source: L. Shapley and H. Scarf, *On Cores and Indivisibility*,
[§6, pp. 30–31](https://rohitvaish.in/data/Papers/%5BShapley,Scarf%5D%20On%20Cores%20and%20Indivisibility.pdf#page=8),
for Gale's supporting prices and the possibility of ties across disjoint cycles available at
the same stage. The integer normalization, the sharp minimum of $R$ distinct prices, and the
pointwise lower bounds with simultaneous attainment are proved here. -/
theorem minimum_competitive_price_levels {x : A ≃ H} {p : H → ℝ} (hp : M.BudgetSupports x p) :
    M.ttcRounds ≤ (range p).ncard ∧ (range M.roundPrice).ncard = M.ttcRounds ∧
    ∀ i, M.ttcRound i ≤ {z ∈ range p | p (M.endowment i) < z}.ncard ∧
      {z ∈ range M.roundPrice | M.roundPrice (M.endowment i) < z}.ncard = M.ttcRound i := by
  let _ := Finite.of_equiv A M.endowment
  obtain rfl : x = M.ttcAllocation := (M.ttc_unique_competitive x).2.2.2.mp ⟨p, hp⟩
  have rank (i : A) :=
    remaining_rank M hp (M.ttcRound i) i (M.mem_ttcRemaining_of_le_ttcRound le_rfl)
  have lift (j : ℕ) (bound : j ≤ M.ttcRounds) :
      (range (fun k : Fin j ↦ M.ttcRounds - k.val)).ncard = j := by
    rw [Set.ncard_range_of_injective (fun a b h ↦ Fin.ext (by
      change M.ttcRounds - a.val = M.ttcRounds - b.val at h; omega)), Nat.card_fin]
  have owner (i : A) : M.roundPrice (M.endowment i) = M.ttcRounds - M.ttcRound i := by
    simp [roundPrice]
  refine ⟨?_, ?_, fun i ↦ ⟨rank i, ?_⟩⟩
  · obtain ⟨v⟩ := ‹Nonempty A›; have pos := M.ttcRound_lt_ttcRounds v
    obtain ⟨i, hi⟩ := round_occurs M (M.ttcRounds - 1) (by omega)
    have sub : dearer M p i ⊂ range p := ⟨fun _ h ↦ h.1, fun inv ↦
      lt_irrefl _ (inv (show p (M.endowment i) ∈ range p from ⟨_, rfl⟩)).2⟩
    have strict := Set.ncard_lt_ncard sub (Set.finite_range p); have := rank i; omega
  · rw [← lift M.ttcRounds le_rfl]; congr 1; ext z; constructor
    · rintro ⟨h, rfl⟩
      exact ⟨⟨M.ttcRound (M.endowment.symm h), M.ttcRound_lt_ttcRounds _⟩, rfl⟩
    · rintro ⟨k, rfl⟩; obtain ⟨i, eq⟩ := round_occurs M k.val k.isLt
      exact ⟨M.endowment i, by rw [owner, eq]⟩
  · rw [← lift (M.ttcRound i) (M.ttcRound_lt_ttcRounds i).le]; congr 1; ext z; constructor
    · rintro ⟨⟨h, rfl⟩, lt⟩; rw [owner] at lt; unfold roundPrice at lt
      exact ⟨⟨_, show M.ttcRound (M.endowment.symm h) < M.ttcRound i by omega⟩, rfl⟩
    · rintro ⟨k, rfl⟩; have bound := M.ttcRound_lt_ttcRounds i
      obtain ⟨j, eq⟩ := round_occurs M k.val (k.isLt.trans bound)
      exact ⟨⟨M.endowment j, by rw [owner, eq]⟩, by rw [owner]; dsimp; omega⟩

end MathlibExt.GameTheory.Matching.HousingMarket
