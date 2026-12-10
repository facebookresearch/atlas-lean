/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Nomination rules and their axioms

Holzman and Moulin's model of impartial nominations: each agent of a finite set `N` nominates one
other agent, and a nomination rule awards a prize to one agent at each profile of nominations. This
module defines nomination profiles (`NominationProfile`), nomination rules (`NominationRule`), the
score of an agent (`NominationProfile.score`), and the axioms of the source:

* `NominationRule.IsImpartial`: no agent's own nomination affects whether that agent wins;
* `NominationRule.IsPositivelyUnanimous`: an agent nominated by every other agent wins;
* `NominationRule.IsNegativelyUnanimous`: an agent nominated by nobody does not win;
* `NominationRule.HasNoExclusion`: every agent wins at some profile;
* `NominationRule.IsMonotone`: an additional nomination of the winner keeps the winner;
* `NominationRule.HasAnonymousBallots`: the winner depends only on the scores.

The source takes `n = |N| ≥ 2`. The definitions here apply to every type of agents, finite where a
score, the number of agents or a sum needs it, with the positive-unanimity threshold `n - 1` taken
in natural-number subtraction.

## References

* R. Holzman and H. Moulin, *Impartial nominations for a prize*, Econometrica 81(1) (2013),
  173–196, https://doi.org/10.3982/ECTA10523; the published version was read. Section 1.2
  (pp. 174–176) and Section 3 (p. 185).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ImpartialNomination

/-- **Nomination profiles.** For a set `N` of agents, a nomination profile is a map `x : N → N` with
`x i ≠ i` for every agent `i`: each agent nominates one other agent. These form the set `N^N_-`.

Source: introduced here, for the nomination profiles of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 174; the published version (the
version read)), which are stated there for a finite set of at least two agents. -/
abbrev NominationProfile (N : Type*) : Type _ := {x : N → N // ∀ i, x i ≠ i}

/-- **Nomination rules.** For a set `N` of agents, a nomination rule is a function `φ` from the
nomination profiles to `N`: at the profile `x`, the prize goes to the agent `φ x`.

Source: introduced here, for the nomination rules of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Definition 1, p. 174; the published version (the
version read)), which are stated there for a finite set of at least two agents. -/
abbrev NominationRule (N : Type*) : Type _ := NominationProfile N → N

namespace NominationProfile

variable {N : Type*}

/-- **Scores of a nomination profile.** The score `s_i(x)` of the agent `i` at the nomination
profile `x`: the number of agents `j` with `x j = i`.

Source: introduced here, for the scores of Holzman and Moulin (Econometrica 81 (2013) 173–196,
https://doi.org/10.3982/ECTA10523, Section 1.2, p. 174; the published version (the version read)),
which are stated there for a finite set of at least two agents. -/
def score [Fintype N] [DecidableEq N] (x : NominationProfile N) (i : N) : ℕ :=
  (Finset.univ.filter fun j => x.1 j = i).card

-- The profile `(y, x_{-i})`: the agent `i` nominates `y ≠ i`, and every other agent as in `x`.
def update [DecidableEq N] (x : NominationProfile N) (i y : N) (h : y ≠ i) :
    NominationProfile N :=
  ⟨Function.update x.1 i y, fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using h
    · simpa [Function.update_of_ne hj] using x.2 j⟩

-- The nomination of `i` in `(y, x_{-i})` is `y`.
@[simp] theorem update_apply_self [DecidableEq N] (x : NominationProfile N) (i y : N)
    (h : y ≠ i) : (x.update i y h).1 i = y := by
  simp [update]

-- The nominations of the agents other than `i` in `(y, x_{-i})` are those of `x`.
theorem update_apply_of_ne [DecidableEq N] (x : NominationProfile N) {i j : N} (y : N)
    (h : y ≠ i) (hj : j ≠ i) : (x.update i y h).1 j = x.1 j := by
  simp [update, Function.update_of_ne hj]

end NominationProfile

namespace NominationRule

variable {N : Type*}

/-- **Impartial nomination rules.** A nomination rule `φ` is impartial if no agent's own nomination
affects whether that agent wins: for every profile `x`, every agent `i` and every `y ≠ i`,
`φ x = i` if and only if `φ (y, x_{-i}) = i`, where `(y, x_{-i})` is the profile `x` with the
nomination of `i` changed to `y`.

Source: introduced here, for the impartiality of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 174; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsImpartial [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i y : N) (h : y ≠ i), φ x = i ↔ φ (x.update i y h) = i

/-- **Positively unanimous nomination rules.** A nomination rule `φ` is positively unanimous if,
for every profile `x` and every agent `i` with score `s_i(x) = n - 1`, where `n` is the number of
agents, `φ x = i`: an agent nominated by every other agent wins.

Source: introduced here, for the positive unanimity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 176; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsPositivelyUnanimous [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i : N), x.score i = Fintype.card N - 1 → φ x = i

/-- **Negatively unanimous nomination rules.** A nomination rule `φ` is negatively unanimous if,
for every profile `x` and every agent `i` with score `s_i(x) = 0`, `φ x ≠ i`: an agent nominated by
nobody does not win.

Source: introduced here, for the negative unanimity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 175; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsNegativelyUnanimous [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i : N), x.score i = 0 → φ x ≠ i

/-- **Nomination rules with no exclusion.** A nomination rule `φ` has no exclusion if every agent
`i` wins at some profile: there is a profile `x` with `φ x = i`.

Source: introduced here, for the no-exclusion axiom of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 176; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def HasNoExclusion (φ : NominationRule N) : Prop :=
  ∀ i : N, ∃ x : NominationProfile N, φ x = i

/-- **Monotone nomination rules.** A nomination rule `φ` is monotone if, for all distinct agents `i`
and `j` and every profile `x` with `φ x = i`, also `φ (i, x_{-j}) = i`, where `(i, x_{-j})` is the
profile `x` with the nomination of `j` changed to `i`.

Source: introduced here, for the monotonicity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 175; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsMonotone [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (i j : N) (h : i ≠ j) (x : NominationProfile N), φ x = i → φ (x.update j i h) = i

/-- **Nomination rules with anonymous ballots.** A nomination rule `φ` has anonymous ballots if
`φ x = φ y` for all profiles `x` and `y` with `s_i(x) = s_i(y)` for every agent `i`: the winner
depends only on the scores.

Source: introduced here, for the anonymous ballots of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 3, p. 185; the published version (the version
read)), which are stated there for a finite set of at least two agents. -/
def HasAnonymousBallots [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ x y : NominationProfile N, (∀ i, x.score i = y.score i) → φ x = φ y

end NominationRule

end MathlibExt.GameTheory.SocialChoice.ImpartialNomination
