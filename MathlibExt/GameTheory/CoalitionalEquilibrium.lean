/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import MathlibExt.GameTheory.NormalForm
public import MathlibExt.GameTheory.PotentialGame

/-!
# Coalitional equilibria in cost-minimization games

Players have dependent strategy types and real costs. A coalition's deviation is a new
profile that agrees with the original one outside the coalition. Strong equilibrium rules
out deviations strictly improving every member's cost. Strong Nash equilibrium rules out
deviations weakly improving every member's cost and strictly improving at least one.
Both definitions allow arbitrary nonempty coalitions, including infinite ones. With the
all-strict criterion restricted to nonempty coalitions of at most `k` players, we obtain
`k`-resilience. No finiteness or decidable equality assumption is needed for these predicates.

Strong Nash implies strong equilibrium, which implies `k`-resilience for every `k`.
With decidable equality on players, singleton coalitions recover the unilateral
`Function.update` deviations in the existing pure Nash predicates.

## References

* Amir Epstein, Michal Feldman and Yishay Mansour, *Strong equilibrium in cost sharing
  connection games*, Games and Economic Behavior 67(1) (2009), 51–68, §2.1, p. 54,
  "Resilience to coalitions" (all-strict strong equilibrium and `k`-strong equilibrium).
  Their introduction (p. 53) credits Aumann (1959) for strong equilibrium.
  https://doi.org/10.1016/j.geb.2008.07.002
* Tim Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture 15, *Best-Case and Strong Nash
  Equilibria* (11 November 2013), Definition 3.1, p. 7 (weak-all/one-strict strong Nash
  equilibrium). https://theory.stanford.edu/~tim/f13/l/l15.pdf
* See also the ATLAS page *Strong equilibrium, strong Nash equilibrium and k-resilience*.
-/

public section

namespace MathlibExt.GameTheory

variable {ι : Type*} {S : ι → Type*}

/-- **Strong equilibrium** (Epstein, Feldman and Mansour, §2.1, p. 54): no nonempty coalition
of players can switch from `s` to a profile agreeing with `s` outside the coalition
and strictly lower the real cost of every member. The coalition need not be finite. -/
def IsStrongEquilibrium (c : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) : Prop :=
  ∀ (C : Set ι), C.Nonempty → ∀ t : (∀ i, S i), (∀ i ∉ C, t i = s i) →
    ¬ ∀ i ∈ C, c i t < c i s

/-- **Strong Nash equilibrium** (Roughgarden, Lecture 15, Definition 3.1, p. 7): no nonempty
coalition of players can switch from `s` to a profile agreeing with `s` outside the coalition,
weakly lower the real cost of every member and strictly lower the cost of some member. The
coalition need not be finite. The name follows Roughgarden; Epstein, Feldman and Mansour,
following Aumann, use *strong equilibrium* for the all-strict notion `IsStrongEquilibrium`. -/
def IsStrongNashEquilibrium (c : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) : Prop :=
  ∀ (C : Set ι), C.Nonempty → ∀ t : (∀ i, S i), (∀ i ∉ C, t i = s i) →
    (∀ i ∈ C, c i t ≤ c i s) → ¬ ∃ i ∈ C, c i t < c i s

/-- **`k`-resilience.** No nonempty coalition of at most `k` players can switch from `s`
to a profile agreeing with `s` outside the coalition and strictly lower the real cost of every
member. For finite games and `k ≥ 1`, this agrees with Epstein, Feldman and Mansour's `k`-strong
equilibrium (§2.1, p. 54), since blocking singleton deviations implies pure Nash. At `k = 0`
this condition is vacuous, whereas their definition still requires pure Nash. -/
def IsKResilient (k : ℕ) (c : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) : Prop :=
  ∀ (C : Finset ι), C.Nonempty → C.card ≤ k → ∀ t : (∀ i, S i),
    (∀ i ∉ C, t i = s i) → ¬ ∀ i ∈ C, c i t < c i s

variable {c : ι → (∀ i, S i) → ℝ} {s : ∀ i, S i}

/-- **Blocking a strict coalitional improvement.** A profile is a strong equilibrium
if and only if, for every nonempty (possibly infinite) coalition and every alternative
profile agreeing outside it, some member has cost at least its original cost. -/
theorem isStrongEquilibrium_iff_exists_cost_le :
    IsStrongEquilibrium c s ↔ ∀ (C : Set ι), C.Nonempty → ∀ t : (∀ i, S i),
      (∀ i ∉ C, t i = s i) → ∃ i ∈ C, c i s ≤ c i t := by
  simp only [IsStrongEquilibrium, not_forall, not_lt, exists_prop]

/-- **Cost equality in weak coalitional improvements.** A profile is a strong Nash
equilibrium if and only if every deviation weakly lowering all coalition members'
costs leaves every member's cost unchanged. The coalition can be any set (including
the empty set), and the alternative profile must agree outside it. -/
theorem isStrongNashEquilibrium_iff_cost_eq :
    IsStrongNashEquilibrium c s ↔ ∀ (C : Set ι) (t : ∀ i, S i),
      (∀ i ∉ C, t i = s i) → (∀ i ∈ C, c i t ≤ c i s) → ∀ i ∈ C, c i t = c i s := by
  constructor
  · intro h C t hagree hweak i hi
    exact le_antisymm (hweak i hi) (le_of_not_gt fun hlt =>
      h C ⟨i, hi⟩ t hagree hweak ⟨i, hi, hlt⟩)
  · intro h C _ t hagree hweak ⟨i, hi, hlt⟩
    exact hlt.ne (h C t hagree hweak i hi)

/-- **Blocking a size-bounded coalitional improvement.** A profile is `k`-resilient
if and only if, for every nonempty coalition of at most `k` players and every
alternative profile agreeing outside it, some member has cost at least its original cost. -/
theorem isKResilient_iff_exists_cost_le {k : ℕ} :
    IsKResilient k c s ↔ ∀ (C : Finset ι), C.Nonempty → C.card ≤ k → ∀ t : (∀ i, S i),
      (∀ i ∉ C, t i = s i) → ∃ i ∈ C, c i s ≤ c i t := by
  simp only [IsKResilient, not_forall, not_lt, exists_prop]

/-- **Strong Nash implies strong equilibrium.** A deviation strictly lowering the cost
of every member of a nonempty coalition also weakly lowers every member's cost
and strictly lowers at least one. -/
theorem IsStrongNashEquilibrium.isStrongEquilibrium (h : IsStrongNashEquilibrium c s) :
    IsStrongEquilibrium c s := by
  intro C hC t hagree hstrict
  obtain ⟨i, hi⟩ := hC
  exact h C ⟨i, hi⟩ t hagree (fun j hj => (hstrict j hj).le) ⟨i, hi, hstrict i hi⟩

/-- **Strong equilibrium implies `k`-resilience.** Restricting to coalitions of at most
`k` players preserves the all-strict blocking condition for every natural number `k`. -/
theorem IsStrongEquilibrium.isKResilient (h : IsStrongEquilibrium c s) (k : ℕ) :
    IsKResilient k c s := by
  intro C hC _ t hagree
  exact h (C : Set ι) hC.to_set t hagree

/-- **Resilience at a smaller coalition bound.** If a profile blocks all strictly improving
coalitional deviations of size at most `l`, it also blocks them at any smaller bound `k`. -/
theorem IsKResilient.of_le {k l : ℕ} (h : IsKResilient l c s) (hkl : k ≤ l) :
    IsKResilient k c s := by
  intro C hC hk t hagree
  exact h C hC (hk.trans hkl) t hagree

/-- **Strong equilibrium is full-size resilience for finitely many players.** A profile in a
finite player type is a strong equilibrium if and only if it is `k`-resilient with `k` equal to
the number of players. -/
theorem isStrongEquilibrium_iff_isKResilient_card [Fintype ι] :
    IsStrongEquilibrium c s ↔ IsKResilient (Fintype.card ι) c s := by
  refine ⟨fun h => h.isKResilient _, ?_⟩
  intro h C hC t hagree hlt
  classical
  let D : Finset ι := Finset.univ.filter (· ∈ C)
  have hmem (i : ι) : i ∈ D ↔ i ∈ C := by simp [D]
  obtain ⟨i, hi⟩ := hC
  exact h D ⟨i, (hmem i).mpr hi⟩ (Finset.card_le_univ _) t
    (fun j hj => hagree j (fun hjC => hj ((hmem j).mpr hjC)))
    (fun j hj => hlt j ((hmem j).mp hj))

variable [DecidableEq ι]

/-- **Singleton resilience is pure Nash.** With decidable equality on players, a profile
is `1`-resilient if and only if it is a pure Nash equilibrium in the cost formulation
`PotentialGame.IsPureNash`, with no finiteness assumption on players or strategies. -/
theorem isKResilient_one_iff_isPureNash : IsKResilient 1 c s ↔ PotentialGame.IsPureNash c s := by
  constructor
  · intro h i a
    apply le_of_not_gt
    exact fun hlt => h {i} (Finset.singleton_nonempty i) (by simp) (Function.update s i a)
      (fun j hj => Function.update_of_ne (by simpa using hj) a s)
      (fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hlt)
  · intro h C hC hcard t hagree hstrict
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard hC.card_pos)
    have ht : t = Function.update s i (t i) :=
      Function.eq_update_iff.mpr ⟨rfl, fun j hj => hagree j (by simpa using hj)⟩
    exact (not_lt_of_ge (h i (t i))) (ht ▸ hstrict i (Finset.mem_singleton_self i))

/-- **Singleton resilience in the cost view of a strategic game.** With decidable equality
on players, `s` is `1`-resilient for `G.cost` (the negative payoffs) if and only if `s`
is a pure Nash equilibrium of `G`. No finiteness assumption is needed. -/
theorem isKResilient_one_cost_iff_isNash (G : StrategicGame ι S) :
    IsKResilient 1 G.cost s ↔ G.IsNash s := by
  rw [isKResilient_one_iff_isPureNash, StrategicGame.isNash_iff_update_le]
  simp only [PotentialGame.IsPureNash, StrategicGame.cost_eq, neg_le_neg_iff]

/-- **Strong equilibrium implies pure Nash.** With decidable equality on players, a
strong equilibrium is a pure Nash equilibrium for the same costs. -/
theorem IsStrongEquilibrium.isPureNash (h : IsStrongEquilibrium c s) :
    PotentialGame.IsPureNash c s :=
  isKResilient_one_iff_isPureNash.mp (h.isKResilient 1)

/-- **Strong Nash equilibrium implies pure Nash.** With decidable equality on players, a
strong Nash equilibrium is a pure Nash equilibrium for the same costs. -/
theorem IsStrongNashEquilibrium.isPureNash (h : IsStrongNashEquilibrium c s) :
    PotentialGame.IsPureNash c s :=
  h.isStrongEquilibrium.isPureNash

end MathlibExt.GameTheory
