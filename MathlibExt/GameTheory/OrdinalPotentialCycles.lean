/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Monotone.Basic
public import MathlibExt.GameTheory.PotentialTypes

@[expose] public section

/-!
# Ordinal potentials, weak improvement cycles and the finite improvement property

Costs are minimised. A unilateral deviation from `s` to `t = Function.update s i a` is
*improving* (`ImprovingMove cost t s`) when the deviator's cost strictly drops, and
*nonworsening* (`NonworseningMove cost t s`) when it does not rise, so ties are allowed. A pure
Nash equilibrium is a profile `s` with `cost i s ≤ cost i (Function.update s i a)` for every
player `i` and strategy `a` (`IsPureNash`).

## Main results

For games with finitely many strategy profiles:

* `exists_isOrdinalPotential_iff_hasNoWeakImprovementCycle`: an ordinal potential exists if and
  only if no closed path of nonworsening unilateral moves contains a strict improvement. This is
  the finite case of Voorneveld and Norde's characterisation, which is stated for countable
  strategy spaces and numbered Theorem 4.1 in §4 of the 1996 working paper.
* `exists_isGeneralizedOrdinalPotential_iff_hasFIP`: a generalized ordinal potential exists if
  and only if every improvement path is finite (Monderer and Shapley 1996, Lemma 2.5).
* `hasFIP_of_isOrdinalPotential`: finite ordinal potential games have the finite improvement
  property (Monderer and Shapley 1996, Lemma 2.3).
* `exists_reflTransGen_isPureNash_of_hasFIP`: under the finite improvement property, a pure Nash
  equilibrium is reachable from every profile along an improvement path. This needs no
  finiteness.

Both potentials constructed here are counts. `strictLowerPotential` counts the profiles strictly
below a profile, where "strictly below" means reachable by nonworsening moves of which at least
one is a strict improvement; ties therefore receive equal potential. `improvementReachPotential`
counts the profiles reachable by a nonempty improvement path.

## References

* D. Monderer and L. S. Shapley, "Potential games", Games Econom. Behav. 14 (1996), 124–143,
  §2, Lemmas 2.3 and 2.5.
* M. Voorneveld and H. Norde, "A characterization of ordinal potential games", FEW Research
  Memorandum 734, Tilburg University (1996), §4, Theorem 4.1; published in Games Econom. Behav.
  19 (1997), 235–242.
-/

namespace MathlibExt.GameTheory.PotentialGame

open Function Relation

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

section Definitions

variable (cost : ι → (∀ i, A i) → ℝ)

/-- `t` arises from `s` by a unilateral deviation that does not raise the deviator's cost. -/
def NonworseningMove (t s : ∀ i, A i) : Prop :=
  ∃ i a, t = Function.update s i a ∧ cost i t ≤ cost i s

/-- `t` is reachable from `s` by nonworsening unilateral moves, at least one of which is a strict
improvement. -/
def StrictlyBelowByMoves (t s : ∀ i, A i) : Prop :=
  ∃ u v, ReflTransGen (NonworseningMove cost) t u ∧ ImprovingMove cost u v ∧
    ReflTransGen (NonworseningMove cost) v s

/-- No closed path of nonworsening unilateral moves contains a strict improvement. -/
def HasNoWeakImprovementCycle : Prop :=
  ∀ s, ¬ StrictlyBelowByMoves cost s s

/-- The finite improvement property: there is no infinite improvement path
(Monderer–Shapley 1996, §2). -/
def HasFIP : Prop :=
  ¬ ∃ f : ℕ → (∀ i, A i), ∀ n, ImprovingMove cost (f (n + 1)) (f n)

/-- The number of profiles strictly below `s`. -/
noncomputable def strictLowerCount (s : ∀ i, A i) : ℕ :=
  {t | StrictlyBelowByMoves cost t s}.ncard

/-- The number of profiles strictly below `s`, as a real number. -/
noncomputable def strictLowerPotential (s : ∀ i, A i) : ℝ :=
  (strictLowerCount cost s : ℝ)

/-- The number of profiles reachable from `s` by a nonempty improvement path. -/
noncomputable def improvementReachCount (s : ∀ i, A i) : ℕ :=
  {t | TransGen (ImprovingMove cost) t s}.ncard

/-- The number of profiles reachable from `s` by a nonempty improvement path, as a real
number. -/
noncomputable def improvementReachPotential (s : ∀ i, A i) : ℝ :=
  (improvementReachCount cost s : ℝ)

end Definitions

variable {cost : ι → (∀ i, A i) → ℝ}

section Moves

/-- A strictly improving move is nonworsening. -/
theorem ImprovingMove.nonworseningMove {t s : ∀ i, A i} (h : ImprovingMove cost t s) :
    NonworseningMove cost t s := by
  obtain ⟨i, a, rfl, hlt⟩ := h
  exact ⟨i, a, rfl, hlt.le⟩

/-- Reversing a unilateral deviation that does not lower the deviator's cost is nonworsening. -/
theorem nonworseningMove_reverse {s : ∀ i, A i} (i : ι) (a : A i)
    (h : cost i s ≤ cost i (Function.update s i a)) :
    NonworseningMove cost s (Function.update s i a) :=
  ⟨i, s i, by simp, h⟩

/-- A strict improvement places its target strictly below its source. -/
theorem StrictlyBelowByMoves.of_improvingMove {t s : ∀ i, A i} (h : ImprovingMove cost t s) :
    StrictlyBelowByMoves cost t s :=
  ⟨t, s, ReflTransGen.refl, h, ReflTransGen.refl⟩

/-- Being strictly below is preserved by a further nonworsening move at the top. -/
theorem StrictlyBelowByMoves.tail_nonworseningMove {x t s : ∀ i, A i}
    (h : StrictlyBelowByMoves cost x t) (hts : NonworseningMove cost t s) :
    StrictlyBelowByMoves cost x s := by
  obtain ⟨u, v, hxu, huv, hvt⟩ := h
  exact ⟨u, v, hxu, huv, hvt.tail hts⟩

/-- Being strictly below is transitive. -/
theorem StrictlyBelowByMoves.trans {x t s : ∀ i, A i}
    (hxt : StrictlyBelowByMoves cost x t) (hts : StrictlyBelowByMoves cost t s) :
    StrictlyBelowByMoves cost x s := by
  obtain ⟨u, v, hxu, huv, hvt⟩ := hxt
  obtain ⟨u', v', htu', hu'v', hv's⟩ := hts
  exact ⟨u, v, hxu, huv,
    hvt.trans (htu'.trans ((ReflTransGen.single hu'v'.nonworseningMove).trans hv's))⟩

/-- A nonworsening move from `s` to `t` puts everything strictly below `t` strictly below
`s`. -/
theorem strictLowerSet_subset_of_nonworseningMove {t s : ∀ i, A i}
    (h : NonworseningMove cost t s) :
    {x | StrictlyBelowByMoves cost x t} ⊆ {x | StrictlyBelowByMoves cost x s} :=
  fun _ hx => StrictlyBelowByMoves.tail_nonworseningMove hx h

end Moves

section OrdinalNecessity

variable {Φ : (∀ i, A i) → ℝ}

/-- An ordinal potential strictly decreases along a strictly improving move. -/
theorem IsOrdinalPotential.lt_of_improvingMove (hΦ : IsOrdinalPotential cost Φ)
    {t s : ∀ i, A i} (h : ImprovingMove cost t s) : Φ t < Φ s := by
  obtain ⟨i, a, rfl, hlt⟩ := h
  exact (hΦ s i a).mp hlt

/-- An ordinal potential does not increase along a nonworsening move. -/
theorem IsOrdinalPotential.le_of_nonworseningMove (hΦ : IsOrdinalPotential cost Φ)
    {t s : ∀ i, A i} (h : NonworseningMove cost t s) : Φ t ≤ Φ s := by
  obtain ⟨i, a, rfl, hle⟩ := h
  have key := hΦ (Function.update s i a) i (s i)
  simp only [Function.update_idem, Function.update_eq_self] at key
  exact not_lt.mp fun hlt => (not_lt.mpr hle) (key.mpr hlt)

/-- An ordinal potential does not increase along a path of nonworsening moves. -/
theorem IsOrdinalPotential.le_of_reflTransGen (hΦ : IsOrdinalPotential cost Φ)
    {t s : ∀ i, A i} (h : ReflTransGen (NonworseningMove cost) t s) : Φ t ≤ Φ s := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (hΦ.le_of_nonworseningMove hbc)

/-- An ordinal potential is strictly smaller at every profile strictly below `s`. -/
theorem IsOrdinalPotential.lt_of_strictlyBelowByMoves
    (hΦ : IsOrdinalPotential cost Φ) {t s : ∀ i, A i} (h : StrictlyBelowByMoves cost t s) :
    Φ t < Φ s := by
  obtain ⟨u, v, htu, huv, hvs⟩ := h
  exact (hΦ.le_of_reflTransGen htu).trans_lt
    ((hΦ.lt_of_improvingMove huv).trans_le (hΦ.le_of_reflTransGen hvs))

/-- An ordinal potential takes equal values across a tie. -/
theorem IsOrdinalPotential.eq_of_cost_eq (hΦ : IsOrdinalPotential cost Φ)
    (s : ∀ i, A i) (i : ι) (a : A i) (h : cost i (Function.update s i a) = cost i s) :
    Φ (Function.update s i a) = Φ s :=
  le_antisymm (hΦ.le_of_nonworseningMove ⟨i, a, rfl, h.le⟩)
    (hΦ.le_of_nonworseningMove (nonworseningMove_reverse i a h.ge))

/-- A game with an ordinal potential has no weak improvement cycle. -/
theorem IsOrdinalPotential.hasNoWeakImprovementCycle (hΦ : IsOrdinalPotential cost Φ) :
    HasNoWeakImprovementCycle cost :=
  fun _ hs => lt_irrefl _ (hΦ.lt_of_strictlyBelowByMoves hs)

/-- Every ordinal potential is a generalized ordinal potential. -/
theorem IsOrdinalPotential.isGeneralizedOrdinalPotential (hΦ : IsOrdinalPotential cost Φ) :
    IsGeneralizedOrdinalPotential cost Φ :=
  fun _ _ h => hΦ.lt_of_improvingMove h

end OrdinalNecessity

section OrdinalSufficiency

variable [Finite (∀ i, A i)]

/-- With finitely many profiles, a nonworsening move does not increase the strict lower
count. -/
theorem strictLowerCount_le_of_nonworseningMove {t s : ∀ i, A i}
    (h : NonworseningMove cost t s) : strictLowerCount cost t ≤ strictLowerCount cost s :=
  Set.ncard_le_ncard (strictLowerSet_subset_of_nonworseningMove h)

/-- With finitely many profiles and no weak improvement cycle, a strictly improving move strictly
decreases the strict lower count. -/
theorem strictLowerCount_lt_of_improvingMove (hc : HasNoWeakImprovementCycle cost)
    {t s : ∀ i, A i} (h : ImprovingMove cost t s) :
    strictLowerCount cost t < strictLowerCount cost s := by
  have hss : {x | StrictlyBelowByMoves cost x t} ⊂ {x | StrictlyBelowByMoves cost x s} :=
    (Set.ssubset_iff_of_subset
      (strictLowerSet_subset_of_nonworseningMove h.nonworseningMove)).2
      ⟨t, StrictlyBelowByMoves.of_improvingMove h, hc t⟩
  exact Set.ncard_lt_ncard hss

/-- With finitely many profiles and no weak improvement cycle, the strict lower count is an
ordinal potential. -/
theorem isOrdinalPotential_strictLowerPotential (hc : HasNoWeakImprovementCycle cost) :
    IsOrdinalPotential cost (strictLowerPotential cost) := by
  intro s i a
  constructor
  · intro hlt
    have hlt' := strictLowerCount_lt_of_improvingMove hc
      (show ImprovingMove cost (Function.update s i a) s from ⟨i, a, rfl, hlt⟩)
    unfold strictLowerPotential
    exact_mod_cast hlt'
  · intro hΦ
    by_contra hnot
    have hle := strictLowerCount_le_of_nonworseningMove
      (nonworseningMove_reverse (cost := cost) i a (not_lt.mp hnot))
    unfold strictLowerPotential at hΦ
    have hle' :
        (strictLowerCount cost s : ℝ) ≤ strictLowerCount cost (Function.update s i a) := by
      exact_mod_cast hle
    exact absurd hΦ (not_lt.mpr hle')

/-- **Ordinal potential games** (Voorneveld–Norde, FEW Research Memorandum 734 (1996), §4,
Theorem 4.1, finite case): with finitely many profiles, an ordinal potential exists if and only
if no closed path of nonworsening unilateral moves contains a strict improvement. -/
theorem exists_isOrdinalPotential_iff_hasNoWeakImprovementCycle :
    (∃ Φ : (∀ i, A i) → ℝ, IsOrdinalPotential cost Φ) ↔ HasNoWeakImprovementCycle cost :=
  ⟨fun ⟨_, hΦ⟩ => hΦ.hasNoWeakImprovementCycle,
    fun hc => ⟨_, isOrdinalPotential_strictLowerPotential hc⟩⟩

end OrdinalSufficiency

section FIP

/-- The finite improvement property is well-foundedness of the improving-move relation. -/
theorem hasFIP_iff_wellFounded : HasFIP cost ↔ WellFounded (ImprovingMove cost) := by
  constructor
  · intro hfip
    refine ⟨fun s => ?_⟩
    by_contra hs
    have step : ∀ x : {x // ¬ Acc (ImprovingMove cost) x},
        ∃ y : {y // ¬ Acc (ImprovingMove cost) y}, ImprovingMove cost y.1 x.1 := by
      rintro ⟨x, hx⟩
      by_contra hno
      exact hx (Acc.intro x fun y hy =>
        Classical.byContradiction fun hy' => hno ⟨⟨y, hy'⟩, hy⟩)
    choose g hg using step
    exact hfip ⟨fun n => (g^[n] ⟨s, hs⟩).1, fun n => by
      simp only [Function.iterate_succ_apply']
      exact hg _⟩
  · rintro hwf ⟨f, hf⟩
    obtain ⟨m, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range f) ⟨f 0, 0, rfl⟩
    exact hmin (f (n + 1)) ⟨n + 1, rfl⟩ (hf n)

/-- A well-founded relation has no cycles: its transitive closure is irreflexive. -/
theorem not_transGen_self_of_wellFounded {α : Type*} {r : α → α → Prop}
    (h : WellFounded r) (a : α) : ¬ TransGen r a a := by
  intro ha
  obtain ⟨m, hm, hmin⟩ := h.transGen.has_min {a} ⟨a, rfl⟩
  rw [Set.mem_singleton_iff] at hm
  subst hm
  exact hmin m rfl ha

/-- A cycle of strict improvements refutes the finite improvement property. -/
theorem not_hasFIP_of_improvementCycle {s : ∀ i, A i}
    (h : TransGen (ImprovingMove cost) s s) : ¬ HasFIP cost :=
  fun hfip => not_transGen_self_of_wellFounded (hasFIP_iff_wellFounded.1 hfip) s h

/-- With finitely many profiles, a generalized ordinal potential gives the finite improvement
property (Monderer–Shapley 1996, Lemma 2.5, one direction). -/
theorem hasFIP_of_isGeneralizedOrdinalPotential [Finite (∀ i, A i)]
    {Φ : (∀ i, A i) → ℝ} (hΦ : IsGeneralizedOrdinalPotential cost Φ) : HasFIP cost := by
  rintro ⟨f, hf⟩
  have hanti : StrictAnti (Φ ∘ f) := strictAnti_nat_of_succ_lt fun n => hΦ (hf n)
  exact not_injective_infinite_finite f hanti.injective.of_comp

/-- With finitely many profiles and a well-founded improving-move relation, a strictly
improving move strictly decreases the number of profiles reachable by improvements. -/
theorem improvementReachCount_lt_of_improvingMove [Finite (∀ i, A i)]
    (hwf : WellFounded (ImprovingMove cost)) {t s : ∀ i, A i} (h : ImprovingMove cost t s) :
    improvementReachCount cost t < improvementReachCount cost s := by
  have hsub : {x | TransGen (ImprovingMove cost) x t} ⊆
      {x | TransGen (ImprovingMove cost) x s} :=
    fun _ hx => TransGen.tail hx h
  have hss := (Set.ssubset_iff_of_subset hsub).2
    ⟨t, TransGen.single h, not_transGen_self_of_wellFounded hwf t⟩
  exact Set.ncard_lt_ncard hss

/-- With finitely many profiles and the finite improvement property, the improvement reach
count is a generalized ordinal potential. -/
theorem isGeneralizedOrdinalPotential_improvementReachPotential [Finite (∀ i, A i)]
    (hfip : HasFIP cost) :
    IsGeneralizedOrdinalPotential cost (improvementReachPotential cost) := by
  intro t s h
  have hlt := improvementReachCount_lt_of_improvingMove (hasFIP_iff_wellFounded.1 hfip) h
  unfold improvementReachPotential
  exact_mod_cast hlt

/-- **Finite improvement property** (Monderer–Shapley 1996, Lemma 2.5): with finitely many
profiles, a generalized ordinal potential exists if and only if every improvement path is
finite. -/
theorem exists_isGeneralizedOrdinalPotential_iff_hasFIP [Finite (∀ i, A i)] :
    (∃ Φ : (∀ i, A i) → ℝ, IsGeneralizedOrdinalPotential cost Φ) ↔ HasFIP cost :=
  ⟨fun ⟨_, hΦ⟩ => hasFIP_of_isGeneralizedOrdinalPotential hΦ,
    fun h => ⟨_, isGeneralizedOrdinalPotential_improvementReachPotential h⟩⟩

/-- Finite ordinal potential games have the finite improvement property (Monderer–Shapley 1996,
Lemma 2.3). -/
theorem hasFIP_of_isOrdinalPotential [Finite (∀ i, A i)] {Φ : (∀ i, A i) → ℝ}
    (hΦ : IsOrdinalPotential cost Φ) : HasFIP cost :=
  hasFIP_of_isGeneralizedOrdinalPotential hΦ.isGeneralizedOrdinalPotential

end FIP

section Nash

/-- A profile is a pure Nash equilibrium exactly when no strictly improving move leaves it. -/
theorem isPureNash_iff_forall_not_improvingMove (s : ∀ i, A i) :
    IsPureNash cost s ↔ ∀ t, ¬ ImprovingMove cost t s := by
  constructor
  · rintro h t ⟨i, a, rfl, hlt⟩
    exact absurd (h i a) (not_le.mpr hlt)
  · intro h i a
    exact not_lt.mp fun hlt => h _ ⟨i, a, rfl, hlt⟩

/-- Under the finite improvement property, a pure Nash equilibrium is reachable from every
profile along an improvement path. -/
theorem exists_reflTransGen_isPureNash_of_hasFIP (hfip : HasFIP cost) (s : ∀ i, A i) :
    ∃ t, ReflTransGen (ImprovingMove cost) t s ∧ IsPureNash cost t := by
  obtain ⟨m, hm, hmin⟩ := (hasFIP_iff_wellFounded.1 hfip).has_min
    {t | ReflTransGen (ImprovingMove cost) t s} ⟨s, ReflTransGen.refl⟩
  exact ⟨m, hm, (isPureNash_iff_forall_not_improvingMove m).2
    fun t ht => hmin t (ReflTransGen.head ht hm) ht⟩

/-- A game with finitely many profiles, at least one profile and an ordinal potential has a pure
Nash equilibrium. -/
theorem exists_isPureNash_of_isOrdinalPotential [Finite (∀ i, A i)] [Nonempty (∀ i, A i)]
    {Φ : (∀ i, A i) → ℝ} (hΦ : IsOrdinalPotential cost Φ) : ∃ t, IsPureNash cost t := by
  obtain ⟨t, -, ht⟩ := exists_reflTransGen_isPureNash_of_hasFIP
    (hasFIP_of_isOrdinalPotential hΦ) (Classical.arbitrary _)
  exact ⟨t, ht⟩

end Nash

end MathlibExt.GameTheory.PotentialGame
