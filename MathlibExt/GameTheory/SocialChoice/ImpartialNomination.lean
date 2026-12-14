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

/-- **Nomination profiles.** For a set $N$ of agents, a profile is a map $x:N\to N$ such that
$x(i)\ne i$ for every agent $i$. Write $N^N_-$ for the set of these profiles.

Source: introduced here, for the nomination profiles of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 174; the published version (the
version read)), which are stated there for a finite set of at least two agents. -/
abbrev NominationProfile (N : Type*) : Type _ := {x : N → N // ∀ i, x i ≠ i}

/-- **Nomination rules.** For a set $N$ of agents, a nomination rule $\phi$ assigns one agent in
$N$ to each nomination profile $x$. The winner is $\phi(x)$.

Source: introduced here, for the nomination rules of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Definition 1, p. 174; the published version (the
version read)), which are stated there for a finite set of at least two agents. -/
abbrev NominationRule (N : Type*) : Type _ := NominationProfile N → N

namespace NominationProfile

variable {N : Type*}

/-- **Scores of a nomination profile.** For a finite set of agents, the score $s_i(x)$ of agent
$i$ at profile $x$ is the number of agents $j$ for which $x(j)=i$.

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

/-- **Impartial nomination rules.** For any profile $x$, agent $i$ and replacement nominee
$y\ne i$, let $x'$ change only the ballot of $i$ to $y$. A rule $\phi$ is impartial if
$\phi(x)=i$ if and only if $\phi(x')=i$ for every such choice.

Source: introduced here, for the impartiality of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 174; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsImpartial [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i y : N) (h : y ≠ i), φ x = i ↔ φ (x.update i y h) = i

/-- **Positively unanimous nomination rules.** On a finite set of $n$ agents, a rule $\phi$ is
positively unanimous if, at every profile $x$, every agent $i$ with $n-1$ nominations wins:
$\phi(x)=i$. The subtraction is in the natural numbers.

Source: introduced here, for the positive unanimity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 176; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsPositivelyUnanimous [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i : N), x.score i = Fintype.card N - 1 → φ x = i

/-- **Negatively unanimous nomination rules.** On a finite set of agents, a rule $\phi$ is
negatively unanimous if, at every profile $x$, each agent $i$ with no nominations satisfies
$\phi(x)\ne i$.

Source: introduced here, for the negative unanimity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 175; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsNegativelyUnanimous [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (x : NominationProfile N) (i : N), x.score i = 0 → φ x ≠ i

/-- **Nomination rules with no exclusion.** A rule $\phi$ has no exclusion if for every agent
$i$ there is a nomination profile $x$ at which $\phi(x)=i$.

Source: introduced here, for the no-exclusion axiom of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 176; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def HasNoExclusion (φ : NominationRule N) : Prop :=
  ∀ i : N, ∃ x : NominationProfile N, φ x = i

/-- **Monotone nomination rules.** A rule $\phi$ is monotone if the following holds for every
profile $x$ and all distinct agents $i,j$: if $\phi(x)=i$, then $i$ still wins when only
agent $j$ changes their nomination to $i$.

Source: introduced here, for the monotonicity of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 1.2, p. 175; the published version (the
version read)), which is stated there for a finite set of at least two agents. -/
def IsMonotone [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ (i j : N) (h : i ≠ j) (x : NominationProfile N), φ x = i → φ (x.update j i h) = i

/-- **Nomination rules with anonymous ballots.** On a finite set of agents, a rule $\phi$ has
anonymous ballots if $\phi(x)=\phi(y)$ for any two profiles $x,y$ that give each agent the same
number of nominations.

Source: introduced here, for the anonymous ballots of Holzman and Moulin (Econometrica 81 (2013)
173–196, https://doi.org/10.3982/ECTA10523, Section 3, p. 185; the published version (the version
read)), which are stated there for a finite set of at least two agents. -/
def HasAnonymousBallots [Fintype N] [DecidableEq N] (φ : NominationRule N) : Prop :=
  ∀ x y : NominationProfile N, (∀ i, x.score i = y.score i) → φ x = φ y

end NominationRule

end MathlibExt.GameTheory.SocialChoice.ImpartialNomination
