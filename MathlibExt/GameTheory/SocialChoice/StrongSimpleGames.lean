/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SimpleGame
public import MathlibExt.GameTheory.SocialChoice.Arrow
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

/-!
# Strong simple games, information aggregation and social indeterminacy

A simple game on a set `N` of voters is a cooperative game `v : CoopGame N` with `IsSimple v`, as in
`MathlibExt.GameTheory.SimpleGame`: every coalition is worth `0` or `1`, the empty coalition `0`
and the grand coalition `1`, and a coalition is winning (`IsWinning`) if it is worth `1`. Following
Kalai, this module defines strong games, the probability `P_p` that a random coalition wins, the
social preference of a game on profiles of strict total orders, tournaments, the image of the
social welfare function of a game, and two properties of sequences of games on varying sets of
voters: asymptotically complete aggregation of information and complete social indeterminacy.

## Main definitions

* `IsStrong v`: `v(S) + v(Sᶜ) = 1` for every coalition `S`.
* `winProb v p`: `P_p(v)`, for finitely many voters and `p ∈ [0, 1]`, the probability that
  `v(S) = 1` when the random coalition `S` contains each voter independently with probability
  `p`, under Mathlib's `setBernoulli`.
* `IsTournament T`: `T` is irreflexive and, for distinct `a` and `b`, exactly one of `T a b` and
  `T b a` holds.
* `socialPreference v R`: the social preference `F_v(R)` of the profile `R`, in which `a` is
  preferred to `b` exactly when the coalition of the voters who prefer `a` to `b` is winning.
* `socialWelfareImage v A`: the image of `F_v`, the relations `F_v(R)` on `A` over all profiles.
* `HasAsymptoticallyCompleteAggregation v`: `P_p(v_k) → 1` for every `p ∈ (1/2, 1]`.
* `LeadsToCompleteSocialIndeterminacy v`: every tournament on every finite type of alternatives
  is in the image of `F_{v_k}` for all large `k`.

## Main results

* `isTournament_socialPreference`: the social preference of a strong simple game is a tournament.
* `winProb_eq_sum`: on a finite set of voters and for a game whose coalitions are worth `0` or
  `1`, `P_p(v) = ∑_S p^|S| (1 - p)^(|N| - |S|) v(S)`.

## Implementation notes

Kalai takes strong simple games on a set of `n` voters. The definitions here take any cooperative
game, on any type of voters except in `winProb` and `HasAsymptoticallyCompleteAggregation`, which
take finitely many voters, as on the page: then every set of coalitions is measurable, so `winProb`
is a probability. `isTournament_socialPreference` assumes the game simple and strong, as it needs
both. Monotonicity is assumed nowhere, as in Kalai's Definitions 1.2 and 1.4, although Kalai
introduces the games under a standing assumption of monotonicity and defines `P_p` for a monotone
strong simple game. `P_p` is the measure of the winning coalitions under `setBernoulli Set.univ p`,
the law of a random set that contains each voter independently with probability `p`, so `p` ranges
over `unitInterval`; `winProb_eq_sum` gives the finite sum.

Kalai indexes sequences of games from `1` and complete social indeterminacy gives, for each
number `m` of alternatives, an index `k(m)` from which every asymmetric relation on `m`
alternatives is in the image. Here sequences are indexed by `ℕ`, which changes neither
property, as both concern the tail of the sequence, and the index `k₀` is chosen for each finite
type of alternatives and each tournament, as on the page; as there are finitely many tournaments
on a finite type, and the image of `F_v` is closed under relabelling the alternatives, the
readings agree. The finite types of alternatives are those in `Type`. A tournament is irreflexive,
as Kalai's asymmetric relations are: no alternative is socially preferred to itself, since the
empty coalition loses.

Profiles are `MathlibExt.GameTheory.SocialChoice.ArrowWanted.Profile`, a strict total order for
each voter, read as in `MathlibExt.GameTheory.SocialChoice.Arrow`: `(R i).lt a b` means that
voter `i` prefers `a` to `b`. The existing `IsTournament` of
`MathlibExt.Combinatorics.Digraph.TransitiveSubtournament` is stated on `Fin n` only.

## References

* G. Kalai, *Social Indeterminacy*, Econometrica 72(5) (2004) 1565–1581; read in the
  discussion-paper version, Center for the Study of Rationality, Hebrew University, Discussion
  Paper 362 (June 2004), Section 1: p. 3 (asymmetric relations), p. 5 (simple and strong games,
  and the standing assumption of monotonicity), p. 6 (`P_p` and Definition 1.2) and p. 7 (the
  social welfare function of a strong simple game, its image, and Definition 1.4).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.SocialChoice.SocialIndeterminacy

open MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {N : Type*}

/-- **Strong game.** Let $N$ be a set of voters and $v$ a cooperative game on $N$, which assigns a
real number $v(S)$ to each coalition $S \subseteq N$, with $v(\emptyset) = 0$. The game is strong
if $v(S) + v(N \setminus S) = 1$ for every coalition $S \subseteq N$.

Source: introduced here, for the strong simple games of G. Kalai, *Social Indeterminacy*,
Econometrica 72(5) (2004) 1565–1581; read in the discussion-paper version, Center for the Study of
Rationality, Hebrew University, Discussion Paper 362 (June 2004), p. 5, where they are stated for
simple games on a set $N$ of players (voters), which assign to every coalition the value $1$ or $0$,
with $v(\emptyset) = 0$ and $v(N) = 1$. -/
def IsStrong (v : CoopGame N) : Prop :=
  ∀ S : Set N, v.charFun S + v.charFun Sᶜ = 1

/-- **Probability that a random coalition wins.** Let $N$ be a finite set of voters, $v$ a
cooperative game on $N$, which assigns a real number $v(S)$ to each coalition $S \subseteq N$, with
$v(\emptyset) = 0$, and $p \in [0, 1]$. Then $P_p(v)$ is the probability that $v(S) = 1$, where
the random coalition $S \subseteq N$ contains each voter independently with probability $p$: the
measure of the set of coalitions $S$ with $v(S) = 1$ under the product of the Bernoulli
distributions with parameter $p$ on $N$ (Mathlib's `setBernoulli`).

Source: introduced here, for $P_p(G)$ of G. Kalai, *Social Indeterminacy*, Econometrica 72(5) (2004)
1565–1581; read in the discussion-paper version, Center for the Study of Rationality, Hebrew
University, Discussion Paper 362 (June 2004), p. 6 (Definition 1.2 and the paragraph before it),
where it is stated for a monotone strong simple game $G$ describing an election between two
candidates, as the probability that the first candidate is elected when each voter votes for that
candidate with probability $p$ and for the other with probability $1 - p$, independently. -/
noncomputable def winProb [Finite N] (v : CoopGame N) (p : I) : ℝ :=
  setBer((Set.univ : Set N), p).real {S | IsWinning v S}

/-- **Tournament.** A relation $T$ on a type $A$ is a tournament if $T(a, a)$ holds for no
$a \in A$ and, for any two distinct $a, b \in A$, exactly one of $T(a, b)$ and $T(b, a)$ holds.

Source: introduced here, for the asymmetric relations of G. Kalai, *Social Indeterminacy*,
Econometrica 72(5) (2004) 1565–1581; read in the discussion-paper version, Center for the Study of
Rationality, Hebrew University, Discussion Paper 362 (June 2004), p. 3, where they are stated on a
finite set $X$, as the binary relations $R$ such that every pair of elements $x, y$ of $X$ is
ascribed one and only one of $x R y$ and $y R x$. -/
def IsTournament {A : Type*} (T : A → A → Prop) : Prop :=
  (∀ a, ¬ T a a) ∧ ∀ a b, a ≠ b → (T a b ↔ ¬ T b a)

/-- **Social preference of a game.** Let $N$ be a set of voters, $v$ a cooperative game on $N$,
which assigns a real number $v(S)$ to each coalition $S \subseteq N$, with $v(\emptyset) = 0$,
$A$ a type of alternatives and $R = (R_i)_{i \in N}$ a profile of strict total orders on $A$,
where $R_i$ ranks $a$ above $b$ when voter $i$ prefers $a$ to $b$. The social preference
$F_v(R)$ is the relation on $A$ in which $a$ is preferred to $b$ exactly when the coalition of
the voters who prefer $a$ to $b$ is winning, that is, has worth $1$.

Source: introduced here, for the social preference relation of the neutral social welfare function
described by a strong simple game of G. Kalai, *Social Indeterminacy*, Econometrica 72(5) (2004)
1565–1581; read in the discussion-paper version, Center for the Study of Rationality, Hebrew
University, Discussion Paper 362 (June 2004), p. 7, where it is stated for a strong simple game
defined on the set of individuals and the order relations $R_1, \dots, R_n$ that represent their
preferences. -/
def socialPreference {A : Type*} (v : CoopGame N) (R : Profile A N) (a b : A) : Prop :=
  IsWinning v {i | (R i).lt a b}

/-- **Image of the social welfare function of a game.** Let $N$ be a set of voters, $v$ a
cooperative game on $N$, which assigns a real number $v(S)$ to each coalition $S \subseteq N$,
with $v(\emptyset) = 0$, and $A$ a type of alternatives. The image of $F_v$ is the set of the
relations $F_v(R)$ on $A$ over all profiles $R = (R_i)_{i \in N}$ of strict total orders on $A$,
where $F_v(R)$ prefers $a$ to $b$ exactly when the coalition of the voters who prefer $a$ to $b$
has worth $1$.

Source: introduced here, for the image of a social welfare function of G. Kalai, *Social
Indeterminacy*, Econometrica 72(5) (2004) 1565–1581; read in the discussion-paper version, Center
for the Study of Rationality, Hebrew University, Discussion Paper 362 (June 2004), p. 7, where it is
stated as the set of asymmetric relations that derive from a social welfare function for some
profile of individual preferences, and taken for the neutral social welfare function described by a
strong simple game (Definition 1.4). -/
def socialWelfareImage (v : CoopGame N) (A : Type*) : Set (A → A → Prop) :=
  Set.range (socialPreference (A := A) v)

/-- **Asymptotically complete aggregation of information.** Let $(v_k)_{k \in \mathbb{N}}$ be a
sequence of cooperative games, $v_k$ on a finite set $N_k$ of voters, each assigning a real
number $v_k(S)$ to each coalition $S \subseteq N_k$, with $v_k(\emptyset) = 0$. The sequence has
asymptotically complete aggregation of information if $P_p(v_k) \to 1$ as $k \to \infty$ for
every $p \in (1/2, 1]$, where $P_p(v_k)$ is the probability that $v_k(S) = 1$ when the random
coalition $S \subseteq N_k$ contains each voter independently with probability $p$.

Source: introduced here, for the sequences with asymptotically complete aggregation of information
of G. Kalai, *Social Indeterminacy*, Econometrica 72(5) (2004) 1565–1581; read in the
discussion-paper version, Center for the Study of Rationality, Hebrew University, Discussion
Paper 362 (June 2004), Definition 1.2, p. 6, where they are stated for sequences
$(G_k)_{k = 1, 2, \dots}$ of strong simple games, for every $p > 1/2$. -/
def HasAsymptoticallyCompleteAggregation {N : ℕ → Type*} [∀ k, Finite (N k)]
    (v : ∀ k, CoopGame (N k)) : Prop :=
  ∀ p : I, (1 / 2 : ℝ) < p → Tendsto (fun k => winProb (v k) p) atTop (𝓝 1)

/-- **Complete social indeterminacy.** Let $(v_k)_{k \in \mathbb{N}}$ be a sequence of
cooperative games, $v_k$ on a set $N_k$ of voters, each assigning a real number $v_k(S)$ to each
coalition $S \subseteq N_k$, with $v_k(\emptyset) = 0$. The sequence leads to complete social
indeterminacy if for every finite type $A$ of alternatives and every tournament $T$ on $A$ there
is $k_0$ such that $T$ is in the image of $F_{v_k}$ for every $k \ge k_0$: there is a profile
$R$ of strict total orders on $A$, one for each voter in $N_k$, with $F_{v_k}(R) = T$, where
$F_{v_k}(R)$ prefers $a$ to $b$ exactly when the coalition of the voters who prefer $a$ to $b$
has worth $1$. A tournament on $A$ is a relation $T$ such that $T(a, a)$ holds for no $a$ and,
for any two distinct $a, b \in A$, exactly one of $T(a, b)$ and $T(b, a)$ holds.

Source: introduced here, for the sequences that lead to complete social indeterminacy of G. Kalai,
*Social Indeterminacy*, Econometrica 72(5) (2004) 1565–1581; read in the discussion-paper version,
Center for the Study of Rationality, Hebrew University, Discussion Paper 362 (June 2004),
Definition 1.4, p. 7, where they are stated for sequences of strong simple games, with an index
$k(m)$ for each number $m$ of alternatives and each asymmetric relation on a set of $m$
alternatives. -/
def LeadsToCompleteSocialIndeterminacy {N : ℕ → Type*} (v : ∀ k, CoopGame (N k)) : Prop :=
  ∀ (A : Type) [Finite A] (T : A → A → Prop), IsTournament T →
    ∃ k₀, ∀ k ≥ k₀, T ∈ socialWelfareImage (v k) A

/-- **The social preference of a strong simple game is a tournament.** Let $N$ be a set of
voters, $v$ a simple game on $N$, which assigns to each coalition $S \subseteq N$ the worth
$v(S) \in \{0, 1\}$, with $v(\emptyset) = 0$ and $v(N) = 1$, and suppose that $v$ is strong:
$v(S) + v(N \setminus S) = 1$ for every coalition $S$. Let $A$ be a type of alternatives and $R$
a profile of strict total orders on $A$, one for each voter. Then the social preference
$F_v(R)$, in which $a$ is preferred to $b$ exactly when the coalition of the voters who prefer
$a$ to $b$ is winning, is a tournament on $A$: no alternative is preferred to itself and, for
any two distinct alternatives, exactly one is preferred to the other.

Source: derived here. A social welfare function associates an asymmetric relation with every
profile, and this rule describes such a function by a strong simple game, in G. Kalai, *Social
Indeterminacy*, Econometrica 72(5) (2004) 1565–1581; read in the discussion-paper version, Center
for the Study of Rationality, Hebrew University, Discussion Paper 362 (June 2004), p. 7. -/
theorem isTournament_socialPreference {A : Type*} {v : CoopGame N} (hv : IsSimple v)
    (hs : IsStrong v) (R : Profile A N) : IsTournament (socialPreference v R) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · simp only [socialPreference, IsWinning, (R _).irrefl, Set.ofPred_false, v.empty]
    norm_num
  · have hcompl : {i | (R i).lt b a} = {i | (R i).lt a b}ᶜ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      constructor
      · exact fun hba hab' => (R i).irrefl a ((R i).trans hab' hba)
      · exact fun h => ((R i).total hab).resolve_left h
    have h1 := hs {i | (R i).lt a b}
    simp only [socialPreference, IsWinning, hcompl]
    rcases hv.zeroOne {i | (R i).lt a b} with h | h
    · have h2 : v.charFun {i | (R i).lt a b}ᶜ = 1 := by linarith
      simp [h, h2]
    · have h2 : v.charFun {i | (R i).lt a b}ᶜ = 0 := by linarith
      simp [h, h2]

/-- **The probability that a random coalition wins, as a finite sum.** Let $N$ be a finite set of
voters, $v$ a cooperative game on $N$ whose coalitions are all worth $0$ or $1$, and
$p \in [0, 1]$. Then

$$P_p(v) = \sum_{S \subseteq N} p^{\lvert S\rvert} (1 - p)^{\lvert N\rvert - \lvert S\rvert} v(S),$$

where $P_p(v)$ is the probability that $v(S) = 1$ when the random coalition $S \subseteq N$
contains each voter independently with probability $p$.

Source: derived here, for $P_p(G)$ of G. Kalai, *Social Indeterminacy*, Econometrica 72(5) (2004)
1565–1581; read in the discussion-paper version, Center for the Study of Rationality, Hebrew
University, Discussion Paper 362 (June 2004), p. 6. -/
theorem winProb_eq_sum [Fintype N] (v : CoopGame N) (hv : IsZeroOne v) (p : I) :
    winProb v p = ∑ S : Finset N, (p : ℝ) ^ S.card * (1 - p : ℝ) ^ (Fintype.card N - S.card) *
      v.charFun S := by
  classical
  set F : Finset (Finset N) := Finset.univ.filter (fun S => IsWinning v (S : Set N)) with hF
  have hE : {S : Set N | IsWinning v S} =
      ((F.image (fun S : Finset N => (S : Set N)) : Finset (Set N)) : Set (Set N)) := by
    ext T
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hF,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨T.toFinset, by simpa using h, by simp⟩
    · rintro ⟨S, hS, rfl⟩
      exact hS
  rw [winProb, hE, ← sum_measureReal_singleton,
    Finset.sum_image (fun _ _ _ _ h => Finset.coe_injective h), Finset.sum_filter]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ]
  have hdiff : ((Set.univ : Set N) \ (S : Set N)).ncard = Fintype.card N - S.card := by
    rw [← Finset.coe_univ, ← Finset.coe_sdiff, Set.ncard_coe_finset, Finset.card_sdiff_of_subset
      (Finset.subset_univ S), Finset.card_univ]
  rw [Set.ncard_coe_finset, hdiff]
  rcases hv S with h | h
  · simp [IsWinning, h]
  · simp [IsWinning, h]

end MathlibExt.GameTheory.SocialChoice.SocialIndeterminacy
