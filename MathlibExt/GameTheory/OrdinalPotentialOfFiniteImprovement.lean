/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialTypes
public import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# A tie-free finite game with the finite improvement property has an ordinal potential

Count the profiles reachable from a profile by nonempty improvement paths. An improving move
from `s` to `t` makes every profile reachable from `t` reachable from `s`, and adds `t` itself,
which is not reachable from `t` because improvement paths cannot return to their start under
the finite improvement property. So the count strictly decreases along improving moves. Without
unilateral cost ties every unilateral change is an improving move or the reverse of one, so the
count is an ordinal potential.

Source: Dov Monderer and Lloyd S. Shapley, "Potential Games", Games and Economic Behavior, 1996.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PotentialGame

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*}

/-- The number of profiles reachable from `s` by nonempty improvement paths is a generalized
ordinal potential when the improvement relation is well founded and there are finitely many
profiles. -/
private theorem ncard_lt_of_improvingMove [Finite (∀ i, S i)] {cost : ι → (∀ i, S i) → ℝ}
    (hfip : WellFounded (ImprovingMove cost)) {t s : ∀ i, S i} (h : ImprovingMove cost t s) :
    {u | Relation.TransGen (ImprovingMove cost) u t}.ncard <
      {u | Relation.TransGen (ImprovingMove cost) u s}.ncard := by
  refine Set.ncard_lt_ncard ⟨fun u hu => Relation.TransGen.tail hu h, fun hsub => ?_⟩
    (Set.toFinite _)
  have ht : Relation.TransGen (ImprovingMove cost) t t := hsub (Relation.TransGen.single h)
  exact (hfip.transGen.irrefl.irrefl t) ht

/-- **A tie-free finite game with the finite improvement property has an ordinal potential.**
Let a game with real costs `cost` have finitely many strategy profiles and the finite improvement
property (the improving-move relation is well founded: every sequence of strictly improving
unilateral moves is finite), and have no unilateral cost ties: for every player `i`, profile `s`
and distinct `a, b ∈ S i`, `cost i (s[i ↦ a]) ≠ cost i (s[i ↦ b])`. Then the game admits an
ordinal potential.

Source: Dov Monderer and Lloyd S. Shapley, "Potential Games", Games and Economic Behavior,
1996. -/
theorem exists_isOrdinalPotential_of_wellFounded [Finite (∀ i, S i)]
    {cost : ι → (∀ i, S i) → ℝ} (hfip : WellFounded (ImprovingMove cost))
    (hties : ∀ i (s : ∀ i, S i) (a b : S i), a ≠ b →
      cost i (Function.update s i a) ≠ cost i (Function.update s i b)) :
    ∃ Φ : (∀ i, S i) → ℝ, IsOrdinalPotential cost Φ := by
  refine ⟨fun s => ({u | Relation.TransGen (ImprovingMove cost) u s}.ncard : ℝ),
    fun s i a => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · beta_reduce
    exact_mod_cast ncard_lt_of_improvingMove hfip ⟨i, a, rfl, hlt⟩
  · beta_reduce at hlt
    by_contra hge
    push Not at hge
    by_cases ha : a = s i
    · subst ha
      rw [Function.update_eq_self] at hlt
      exact lt_irrefl _ hlt
    · have hne := hties i s a (s i) ha
      rw [Function.update_eq_self] at hne
      have hgt : cost i s < cost i (Function.update s i a) := lt_of_le_of_ne hge hne.symm
      have hmove : ImprovingMove cost s (Function.update s i a) :=
        ⟨i, s i, by rw [Function.update_idem, Function.update_eq_self], hgt⟩
      have := ncard_lt_of_improvingMove hfip hmove
      have : (({u | Relation.TransGen (ImprovingMove cost) u s}.ncard : ℕ) : ℝ) <
          ({u | Relation.TransGen (ImprovingMove cost) u (Function.update s i a)}.ncard : ℕ) := by
        exact_mod_cast this
      linarith

end MathlibExt.GameTheory.PotentialGame
