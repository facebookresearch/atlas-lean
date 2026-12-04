# Social choice and rank aggregation: from ballots to impossibility theorems

Three committee members rank three proposals. One ranks A above B above C, one B above C above A, and one C above A above B. Every proposal loses a head-to-head vote two to one. Which ranking should the committee report, and would a cleverer rule do better? This one-semester course answers in fourteen weekly steps, with paper, a tally sheet or a few lines of code. By the end you should be able to compute what the common rules return on a small profile, prove which axioms a rule satisfies or violates, say exactly what Arrow's and the Gibbard–Satterthwaite theorems quantify over, decide small manipulation problems and explain why the weighted coalitional version is NP-complete, and reproduce the capstone answer: three tied optimal rankings, each agreeing with the ballots on 5 of the 9 voter–pair comparisons, with a tie-break that cannot preserve both anonymity and neutrality.

**Before starting.** You need finite sets, counting (including $\binom{m}{2}$), permutations, induction and proof by contradiction. Weeks 11–12 also use decision problems, binary encodings and polynomial-time many-one reductions; the one complexity result taken as given is that [PARTITION is NP-complete](../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/partition-problem/partition-np-complete.md). The course uses no numerical utilities, money, transfers or probability, and matching markets are not part of it.

**Course scope and sources.** The locators below were checked against the linked files.

- N. Nisan, “Introduction to mechanism design (for computer scientists)”, chapter 9 of Nisan, Roughgarden, Tardos and Vazirani (eds.), [*Algorithmic Game Theory*](https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf), Cambridge University Press, 2007: §9.2.1 (Condorcet's paradox, p. 211); §9.2.2 (plurality and Borda, p. 211; Definition 9.1, p. 212); §9.2.3 (Definition 9.2, p. 212; Theorem 9.3, p. 213); §9.2.4 (Definitions 9.4 and 9.7 and Theorem 9.8, p. 214).
- W. S. Zwicker, “Introduction to the theory of voting”, chapter 2 of Brandt, Conitzer, Endriss, Lang and Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University Press, 2016, §§2.2–2.4 and 2.6–2.9. The [linked file](https://staff.fnwi.uva.nl/u.endriss/handbook/chapter2zwicker.pdf) is the author's draft of 26 July 2014 (Draft III). Definition, proposition, theorem and equation numbers quoted below are that draft's and are marked “(draft)”.
- K. O. May, “A set of independent necessary and sufficient conditions for simple majority decision”, [*Econometrica* 20(4) (1952), 680–684](https://doi.org/10.2307/1907651): Conditions I–II, p. 681; Conditions III–IV and the Theorem, p. 682; the sufficiency proof, pp. 682–683, statements (2)–(4); the independence examples, p. 683.
- J. J. Bartholdi III, C. A. Tovey and M. A. Trick, “The computational difficulty of manipulating an election”, [*Social Choice and Welfare* 6 (1989), 227–241](https://www.cs.cmu.edu/~arielpro/15896s15/docs/BTT89.pdf): §3, Algorithm Greedy-Manipulation, Theorem 1 and its Corollary, pp. 229–230.
- V. Conitzer, T. Sandholm and J. Lang, “When are elections with few candidates hard to manipulate?”, [*Journal of the ACM* 54(3) (2007), Article 14](https://users.cs.duke.edu/~conitzer/manipulationJACM07.pdf): the protocol definitions, p. 5; Definition 1, p. 8; the tie convention after Definition 2, p. 9; Definition 3 (PARTITION), Theorem 6 and Corollary 1, p. 15.
- U. Endriss, Computational Social Choice 2023, [“Automated Reasoning 3”](https://staff.fnwi.uva.nl/u.endriss/teaching/comsoc/2023/slides/7-comsoc-sat-3-2023.pdf), slide 3: one propositional variable for each pair of a profile and an elected alternative.
- A. Karpov, K. Markström, S. Riis and B. Zhou, “Improved lower bounds for the maximum size of Condorcet domains”, [arXiv:2601.07336v1](https://arxiv.org/abs/2601.07336v1) (12 January 2026): the abstract, §1, §2, §5, Table 1 in §6 and Table 4 in §8. This is the dated frontier source for week 14.

## Conventions used throughout

- **Rankings.** A ballot is a [strict total order](../../blueprint/roadmap/Order/ordered-sets/strict-total-orders/strict-total-order.md): irreflexive, transitive and total on distinct alternatives. `ABC` abbreviates $A \succ B \succ C$, “A is ranked above B, which is ranked above C”. In the linked Lean statements the relation of a ranking `r` is read the same way: `r.lt a b` says that `a` is ranked above `b`. Nisan's Definition 9.4 writes $a \prec_i a'$ for “voter $i$ prefers $a'$ to $a$”; translate before comparing formulas.
- **Ranks versus places.** The rank of an alternative is the number of alternatives above it, so the top alternative has rank 0. Nisan's Borda count gives $n - i$ points to place $i$, counting places from 1, where his $n$ is the number of candidates (our $m$); with ranks from 0 the same vector gives $m - 1 - k$ points to rank $k$.
- **Profiles, orders, winner sets, winners.** A [profile](../../blueprint/roadmap/GameTheory/social-choice/arrow-s-impossibility-theorem/profile.md) assigns a ranking to each **labeled** voter; it is a function, not a multiset, so anonymity is a property to prove. A [social welfare function](../../blueprint/roadmap/GameTheory/social-choice/arrow-s-impossibility-theorem/social-welfare-function.md) returns one strict ranking, a score rule returns its [winner set](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/winners.md) (all maximizers), and a [social choice function](../../blueprint/roadmap/GameTheory/social-choice/gibbard-satterthwaite-theorem/social-choice-function.md) in the sense of Nisan's Definition 9.1 returns one alternative. Zwicker's Definition 1 (draft) instead lets a social choice function return a nonempty set, and his Definition 2 (draft) lets a social welfare function return a weak ranking.
- **Projections.** A *projection* is a rule that copies one fixed voter: the social welfare function $p \mapsto p(d)$, or the social choice function returning $d$'s top alternative. Projecting a set of rankings *to winners* means taking the set of their top alternatives.
- **Strict ties.** “$a$ beats $b$” means that strictly more than half of the voters rank $a$ above $b$; a zero margin is a tie, and neither alternative beats the other. A *co-winner* is any member of the winner set; a *unique winner* is the only member. Weeks 11–12 say which of the two a manipulation must achieve.

## Week 1. Ballots, profiles and what a rule returns

**Prerequisites.** Finite sets and binary relations. Lean: [`StrictTotalOrder`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/Order/StrictTotalOrder.lean#L26).

**Goal.** Read a ranking as a set of pair comparisons, and tell a profile, a social order, a winner set and a single winner apart. Read Nisan §9.2.2 and Definition 9.1 (p. 212), and Zwicker §2.2 with Definitions 1–2 (draft).

A ranking of $m$ alternatives fixes one comparison for each of the $\binom{m}{2}$ unordered pairs, and transitivity ties those comparisons together. A rule's output type is a modeling decision: an order on alternatives, a set of alternatives or a single alternative. Most confusion in this subject comes from comparing results about different output types.

**Exercise 1.1.** List the pair comparisons of the ballot `ABC`. Show that the comparisons $A \succ B$ and $B \succ C$ force $A \succ C$, and that $A \succ B$, $B \succ C$, $C \succ A$ together are not a ranking.

*Solution.* The pairs are $\{A,B\}$, $\{B,C\}$ and $\{A,C\}$, with $A \succ B$, $B \succ C$ and $A \succ C$. Transitivity applied to the first two gives the third. If also $C \succ A$, then transitivity applied to $A \succ C$ and $C \succ A$ gives $A \succ A$, contradicting irreflexivity.

**Exercise 1.2.** Of the $2^3 = 8$ ways to orient the three pairs of $\{A,B,C\}$, how many are rankings? How many profiles do three labeled voters have, and how many distinct multisets of three ballots are there?

*Solution.* A ranking is determined by the order of the three alternatives, so there are $3! = 6$; the other two orientations are the cycles $A \succ B \succ C \succ A$ and its reverse. Labeled profiles number $6^3 = 216$. Multisets of size 3 drawn from 6 ballot types number $\binom{6+3-1}{3} = 56$.

*Where it stops.* The ballot type constrains each voter, not what an aggregate of ballots looks like. Week 2 shows a profile whose pairwise majority is one of the two cycles excluded here.

## Week 2. Pairwise tallies and margins

**Prerequisites.** Week 1. Lean: [`Profile`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/Arrow.lean#L74), [`supporters`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/CondorcetCycle.lean#L37).

**Goal.** Compute pairwise tallies and margins, and state the strict-tie convention exactly. Read Nisan §9.2.1 (p. 211) and Zwicker §2.4 with Definition 6 (draft).

The [supporters](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-paradox-a-majority-cycle/supporters.md) of $(a,b)$ are the voters ranking $a$ above $b$, and $a$ [beats](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-paradox-a-majority-cycle/majority-prefers.md) $b$ when they are more than half of the electorate. The [margin](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/net-preference.md) $\mathrm{net}(a,b)$ is the number of supporters of $(a,b)$ minus the number of supporters of $(b,a)$. With strict ballots and $n$ voters the two counts add to $n$ when $a \ne b$, so $\mathrm{net}(a,b) = 2\,\#\{i : a \succ_i b\} - n$; hence $a$ [beats $b$ exactly when the margin is positive](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/majority-prefers-iff-net-preference-pos.md), and the margin is [antisymmetric](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/net-preference-antisymm.md).

**Exercise 2.1.** For the opening profile `ABC`, `BCA`, `CAB` (the [Condorcet profile](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-paradox-a-majority-cycle/condorcet-profile.md)), compute all six ordered tallies and the three margins around the cycle. Is there a [Condorcet winner](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/is-condorcet-winner.md)?

*Solution.* $A \succ B$: `ABC`, `CAB`, so 2, and $B \succ A$: 1. $B \succ C$: `ABC`, `BCA`, so 2, and $C \succ B$: `CAB` only, so 1. $C \succ A$: `BCA`, `CAB`, so 2, and $A \succ C$: 1. Each margin $\mathrm{net}(A,B)$, $\mathrm{net}(B,C)$, $\mathrm{net}(C,A)$ equals $+1$, so the majority relation is the [cycle](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-paradox-a-majority-cycle/condorcet-cycle.md) $A \to B \to C \to A$. Every alternative is beaten, so [none is a Condorcet winner](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-paradox-a-majority-cycle/exists-no-condorcet-winner.md).

**Exercise 2.2.** Add a fourth voter `ACB`. Compute the three margins and the majority relation. Then compute the margins of the two-voter profile `ABC`, `CBA`.

*Solution.* With four voters: $A \succ B$ in `ABC`, `CAB`, `ACB`, so $\mathrm{net}(A,B) = 3 - 1 = 2$; $A \succ C$ in `ABC`, `ACB`, so $\mathrm{net}(A,C) = 2 - 2 = 0$; $B \succ C$ in `ABC`, `BCA`, so $\mathrm{net}(B,C) = 0$. The majority relation has one edge, $A$ beats $B$; $A$ is not a Condorcet winner because it does not beat $C$. In `ABC`, `CBA` every pair splits one to one, so all margins are 0 and nobody beats anybody.

*Where it stops.* A zero margin is a tie in both directions, never a defeat in both directions; “not beaten” and “beats” differ exactly on ties. Adding a voter changed a cycle into a relation with ties, not into a ranking.

## Week 3. Plurality, Borda and Copeland: scores, winner sets and tie-breaks

**Prerequisites.** Weeks 1–2. Lean: [`rankAbove`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L122), [`scoringScore`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L128), [`winners`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L94).

**Goal.** Compute three standard rules, see that they can disagree, and separate a winner set from a tie-broken winner. Read Nisan §9.2.2 (p. 211) and Zwicker §2.2 and §2.4 with Definition 8 (draft), which also lists anti-plurality, the veto rule of weeks 11–12.

A [positional scoring rule](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/scoring-score.md) gives each voter's alternative of [rank](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/rank-above.md) $k$ the weight $w(k)$. [Plurality](../../blueprint/roadmap/GameTheory/social-choice/election-control/plurality-rule.md) uses $w = (1, 0, \ldots, 0)$, and the [Borda count](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/single-peakedness-and-borda/borda-score.md) is the [scoring rule](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/scoring-score-borda-vector.md) with $w(k) = m - 1 - k$. The [Copeland score](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/copeland-score.md) is the number of alternatives $a$ beats minus the number that beat $a$.

**Exercise 3.1.** Compute plurality, Borda and Copeland scores and winner sets on the opening cycle and on the profile of three `ABC` voters and two `BCA` voters.

*Solution.* On the cycle each alternative is top once, and each collects $2 + 1 + 0 = 3$ Borda points; each wins once and loses once, so its Copeland score is 0. All three rules return $\{A,B,C\}$. On the five-voter profile, plurality gives $(3, 2, 0)$, so $A$ wins. Borda gives $A$: $3 \cdot 2 + 2 \cdot 0 = 6$, $B$: $3 \cdot 1 + 2 \cdot 2 = 7$, $C$: $3 \cdot 0 + 2 \cdot 1 = 2$, so $B$ wins. The margins are $\mathrm{net}(A,B) = 3 - 2 = 1$, $\mathrm{net}(A,C) = 1$ and $\mathrm{net}(B,C) = 5$, so Copeland gives $(2, 0, -2)$ and $A$ wins. One profile, two different winners.

**Exercise 3.2.** (a) Prove that the winner set of any integer score is nonempty when the set of alternatives is finite and nonempty. (b) The rule “take the winner set, then the alphabetically first member” picks $A$ on the opening cycle. Prove that **no** rule that picks a single alternative can be both anonymous (invariant under relabeling voters) and neutral (relabeling alternatives relabels the choice) on that profile.

*Solution.* (a) A nonempty finite set of integers has a largest element, by induction on its size; every alternative attaining it is a winner. (b) Let $\sigma$ send $A \mapsto B \mapsto C \mapsto A$. Applying $\sigma$ to every ballot turns `ABC`, `BCA`, `CAB` into `BCA`, `CAB`, `ABC`: the same ballots held by other voters. Anonymity gives $f(\sigma P) = f(P)$ and neutrality gives $f(\sigma P) = \sigma(f(P))$, so $f(P) = \sigma(f(P))$. But $\sigma$ fixes no alternative.

*Where it stops.* The scores are neutral and anonymous; the fixed alphabetical order is not neutral, and 3.2(b) shows that some non-neutral or non-anonymous ingredient is unavoidable there. A tie-break selects a winner; it does not prove anything new about the scores. With no alternatives at all, the winner set is empty.

## Week 4. Condorcet extensions versus positional scoring

**Prerequisites.** Weeks 2–3. Lean: [`IsCondorcetWinner`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L160), [`copelandScore`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L77), [`maximinScore`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L134).

**Goal.** Separate rules that always elect a Condorcet winner from scoring rules. Read Zwicker §2.4 (draft): Definition 6, Condorcet extensions, scoring rules.

A Condorcet winner can be read off the margins: [$a$ is one exactly when its margin against every other alternative is positive](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-consistency/is-condorcet-winner-iff.md). [Copeland](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-consistency/winners-copeland-score-of-is-condorcet-w.md) and [maximin](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-consistency/winners-maximin-score-of-is-condorcet-wi.md), whose [score](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/maximin-score.md) is an alternative's worst margin, then elect exactly that winner, while [Borda can fail to](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-consistency/exists-is-condorcet-winner-not-mem-winne.md).

**Exercise 4.1.** In the five-voter profile of Exercise 3.1, find the Condorcet winner and compute the maximin scores.

*Solution.* $A$ beats $B$ 3 to 2 and $C$ 3 to 2, so $A$ is the Condorcet winner. Maximin scores are $A$: $\min(1, 1) = 1$, $B$: $\min(-1, 5) = -1$, $C$: $\min(-1, -5) = -5$; maximin and Copeland elect $\{A\}$, and Borda elects $\{B\}$.

**Exercise 4.2.** Prove directly that a Condorcet winner $a$ is the unique Copeland winner, for any number of alternatives $m$.

*Solution.* $a$ beats the other $m - 1$ alternatives and is beaten by none, so its score is $m - 1$. Any $b \ne a$ is beaten by $a$, so it has at least one loss and at most $m - 2$ wins: its score is at most $m - 3 < m - 1$.

*Where it stops.* Condorcet consistency speaks only about profiles that have a Condorcet winner. On the cycle every Condorcet extension in this week still returns a three-way tie. One failure of Borda is a single profile, not a claim that Borda usually ignores majorities.

## Week 5. Kendall distance and pairwise agreement

**Prerequisites.** Weeks 1–2; binomial coefficients. Lean: [`kendallTau`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L145), [`kemenyScore`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L150).

**Goal.** Measure how far apart two rankings are, and turn “closest ranking” into “most agreement”. Read Zwicker §2.7 (draft), the Kendall distance and Definition 11.

The [Kendall distance](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/kendall-tau.md) $d_K(r, s)$ counts unordered pairs on which $r$ and $s$ disagree. The [Kemeny score](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/kemeny-score.md) of $r$ sums $d_K$ to all ballots, and a [Kemeny ranking](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/is-kemeny-ranking.md) minimizes it; [one always exists](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/exists-is-kemeny-ranking.md). Define the agreement $\mathrm{agr}(r,s)$ **directly**, as the number of unordered pairs on which $r$ and $s$ agree.

**Exercise 5.1.** Prove $\mathrm{agr}(r,s) + d_K(r,s) = \binom{m}{2}$. Deduce that over a profile of $n$ voters a ranking maximizes total agreement exactly when it minimizes the Kemeny score, and that total agreement is reported out of $n\binom{m}{2}$.

*Solution.* Each unordered pair $\{a,b\}$ of distinct alternatives is ordered one way by $r$ and one way by $s$, so it is counted exactly once, in agreement or in disagreement. Summing over voters gives total agreement $= n\binom{m}{2} - \text{Kemeny score}$, and subtracting from a constant reverses the order of rankings.

**Exercise 5.2.** Compute $d_K(\texttt{ABC}, \texttt{BAC})$ and $d_K(\texttt{ABC}, \texttt{CBA})$. Then treat the edge cases: no alternatives, one alternative, no voters.

*Solution.* Swapping the adjacent $A$ and $B$ changes one pair: distance 1. Reversal changes all three: distance $3 = \binom{3}{2}$, agreement 0; on $m$ alternatives reversal has distance $\binom{m}{2}$. With $m = 0$ or $m = 1$ there is exactly one ranking and no pairs, so both counts are $0 = \binom{m}{2}$. With no voters every ranking has Kemeny score 0, so all $m!$ rankings are Kemeny rankings, with agreement 0 out of 0.

*Where it stops.* Agreement defined as $\binom{m}{2} - d_K$ would make 5.1 a definition rather than a theorem. Counting ordered pairs doubles both sides, so keep one convention.

## Week 6. Reinforcement for Kemeny rankings

**Prerequisites.** Week 5; sums on disjoint sets. Lean: [`IsKemenyRanking`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L155), [`exists_isKemenyRanking`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L359).

**Goal.** Prove that combining two electorates with a common optimal ranking keeps exactly the common optima. Read Zwicker §2.6 (draft), the consistency condition (2.4) and Proposition 5, and §2.7 (draft): Kemeny as a ranking scoring rule and Theorem 9.

**Theorem (reinforcement on rankings).** Let $P$ and $Q$ be profiles of disjoint finite electorates, and $P + Q$ their union. If some ranking is optimal for both, then the optimal rankings of $P + Q$ are exactly the rankings optimal for both.

*Proof.* Kemeny scores add: $K(P+Q, r) = K(P, r) + K(Q, r)$. If $r_0$ is optimal for both, every $s$ has $K(P+Q, s) \ge \min K(P) + \min K(Q) = K(P+Q, r_0)$, with equality exactly when $s$ attains both minima.

**Exercise 6.1.** Take $P = \{\texttt{ABC}, \texttt{ACB}\}$ and $Q = \{\texttt{ABC}, \texttt{BAC}\}$. Find the optimal rankings of $P$, $Q$ and $P + Q$, and check the [Kemeny–Condorcet property](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-consistency/is-kemeny-ranking-top-of-is-condorcet-wi.md).

*Solution.* For $P$, `ABC` and `ACB` score 1 and every other ranking scores at least 3, so the optimum set is $\{\texttt{ABC}, \texttt{ACB}\}$; similarly $Q$'s is $\{\texttt{ABC}, \texttt{BAC}\}$. In $P + Q$, `ABC` scores $0 + 1 + 0 + 1 = 2$, while `ACB` and `BAC` score 4 and the other rankings more, so the optimum set is $\{\texttt{ABC}\}$, the intersection. $A$ beats $B$ three to one and $C$ four to none, so it is the Condorcet winner of $P+Q$, and it tops the optimal ranking.

**Exercise 6.2.** Take $P = \{\texttt{ABC}\}$ and $Q = \{\texttt{CBA}\}$. Compare the optima of $P + Q$ with the intersection.

*Solution.* The optima of $P$ and $Q$ are their ballots, with empty intersection. In $P + Q$ each pair is disagreed with by exactly one voter, so every ranking scores 3 and all six are optimal. The theorem's hypothesis fails, and its conclusion does too.

**Exercise 6.3.** Take $s = \{\texttt{ABC}, \texttt{BAC}\}$ and $t = \{\texttt{ACB}, \texttt{CBA}\}$. Project each optimum set to its set of top alternatives. Does the projection reinforce?

*Solution.* $s$: `ABC` and `BAC` score 1, so its tops are $\{A, B\}$. $t$: `ACB`, `CAB` and `CBA` score 2, the others 4, so its tops are $\{A, C\}$. In $s + t$, `ABC`, `ACB` and `BAC` score 5 and the rest 7, so its tops are $\{A, B\}$. The top sets of $s$ and $t$ meet in $\{A\}$, yet $s + t$ also elects $B$. The ranking optima of $s$ and $t$ are disjoint, so the theorem above says nothing here.

*Where it stops.* Reinforcement holds for **sets of rankings**. After projecting to winners it can fail, as 6.3 shows; Zwicker's Proposition 5 (draft) rules out any consistent Condorcet extension that returns alternatives, for three or more alternatives.

## Week 7. May's theorem for two alternatives

**Prerequisites.** Week 2; finite sums. Lean: [`IsAnonymous`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/MayIndependence.lean#L80), [`IsNeutral`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/MayIndependence.lean#L84), [`IsPositivelyResponsive`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/MayIndependence.lean#L90).

**Goal.** Characterize simple majority between two alternatives when voters and society may be indifferent. Read May, pp. 681–683, and contrast Zwicker §2.4, Proposition 2 (draft).

Each voter casts $-1$, $0$ or $1$ (second alternative, indifference, first alternative), and the rule returns one of the same three values. May's Condition I is that the rule is defined and single-valued on every profile: it is a function. Condition II is anonymity, III is neutrality, $D(-d) = -D(d)$, and IV is [positive responsiveness](../../blueprint/roadmap/GameTheory/social-choice/may-s-theorem-and-independence-of-the-conditions/is-positively-responsive.md): if $D(d) \in \{0, 1\}$ and $d'$ raises one voter's entry and changes no other, then $D(d') = 1$. [May's theorem](../../blueprint/roadmap/GameTheory/social-choice/may-s-theorem.md) says I–IV hold exactly for [simple majority](../../blueprint/roadmap/GameTheory/social-choice/may-s-theorem-and-independence-of-the-conditions/majority.md), $D(d) = \mathrm{sign}(\sum_i d_i)$; it is [proved in Lean](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/MayMajority.lean#L130) with positive responsiveness for several raised entries at once, which is [equivalent to May's one-voter form](../../blueprint/roadmap/GameTheory/social-choice/may-s-theorem-and-independence-of-the-conditions/is-positively-responsive-iff.md).

**Exercise 7.1.** With three voters, compute majority at $d = (1, -1, 0)$, then after raising voter 3 to 1. Then derive the several-raises form from May's one-voter form.

*Solution.* $\sum d_i = 0$, so $D(d) = 0$: a tie. Raising voter 3 gives $(1, -1, 1)$ with sum 1, so the outcome is 1, as Condition IV demands. For several raises from $d$ to $d'$, raise one entry at a time. The first step starts from an outcome in $\{0, 1\}$ and gives 1; every later step starts from 1, so IV applies again, by induction on the number of raised entries.

**Exercise 7.2.** Show that reversed majority, $D(d) = -\mathrm{sign}(\sum_i d_i)$, is anonymous and neutral but not positively responsive. Then show that the constant tie $D \equiv 0$ never lowers its outcome when votes rise, yet still fails Condition IV.

*Solution.* Reversed majority depends only on the sum, so it is anonymous, and $D(-d) = -\mathrm{sign}(-\sum_i d_i) = \mathrm{sign}(\sum_i d_i) = -D(d)$. At $d = (0,0,0)$ the outcome is 0, but raising voter 1 gives $D(1,0,0) = -1 \ne 1$; this is [May's example (IV)](../../blueprint/roadmap/GameTheory/social-choice/may-s-theorem-and-independence-of-the-conditions/not-is-positively-responsive-reversed-ma.md). The constant tie is anonymous and neutral ($-0 = 0$), and it never lowers its outcome, but at $d = (0,0,0)$ raising voter 1 leaves the outcome 0.

*Where it stops.* May's independence examples (p. 683) separate Conditions II–IV; Condition I is the function type itself, so its example, undefined at ties, is not such a function. Zwicker's Proposition 2 (draft) is a different statement: strict two-alternative ballots, set-valued outcomes, and for an odd electorate monotonicity in place of positive responsiveness. The constant tie shows that with indifference allowed, monotonicity alone is not enough.

## Week 8. Arrow's theorem

**Prerequisites.** Weeks 1, 2 and 7. Lean: [`SocialWelfareFunction`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/Arrow.lean#L77), [`IsPareto`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/Arrow.lean#L82), [`IsIIA`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/Arrow.lean#L90).

**Goal.** State Arrow's theorem for every finite nonempty electorate and every finite set of at least three alternatives, and connect the textbook form to the one proved. Read Nisan §9.2.3, Definition 9.2 and Theorem 9.3 with its proof (pp. 212–213).

[Arrow's theorem as proved](../../blueprint/roadmap/GameTheory/social-choice/arrow-s-impossibility-theorem/arrow-impossibility-general.md) takes a rule from unrestricted profiles to strict rankings satisfying [pairwise Pareto](../../blueprint/roadmap/GameTheory/social-choice/arrow-s-impossibility-theorem/is-pareto.md) (if every voter ranks $a$ above $b$, so does society) and [independence of irrelevant alternatives](../../blueprint/roadmap/GameTheory/social-choice/arrow-s-impossibility-theorem/is-iia.md), and concludes that one voter $d$ is a dictator: whenever $d$ ranks $a$ above $b$, so does society, on every profile. Nisan states unanimity on the diagonal, $F(\prec, \ldots, \prec) = \prec$, and a dictator as $F(\prec_1, \ldots, \prec_n) = \prec_i$.

**Exercise 8.1.** (a) Assuming IIA, prove that diagonal unanimity holds exactly when pairwise Pareto does. (b) For strict rankings, prove that “society copies every comparison of voter $d$” holds exactly when $F(p) = p(d)$ for every profile $p$.

*Solution.* (a) Pareto gives unanimity: at a constant profile every voter ranks each pair as $\prec$ does, so society ranks every pair the same way, and two strict rankings with the same comparisons are equal. Conversely, suppose every voter of $p$ ranks $a$ above $b$. Pick any ranking $\succ$ with $a$ above $b$ and the constant profile $q = (\succ, \ldots, \succ)$. Each voter compares $a$ and $b$ the same way in $p$ and $q$, so IIA gives $F(p)$ and $F(q)$ the same comparison, and unanimity makes $F(q) = \succ$, which ranks $a$ above $b$. (b) If $F(p) = p(d)$, society copies $d$. Conversely, if $d$ ranks $a$ above $b$ then so does $F(p)$; if $d$ ranks $b$ above $a$, then $F(p)$ ranks $b$ above $a$, so not $a$ above $b$. The two rankings have the same comparisons, so they are equal.

**Exercise 8.2.** Check that the projection $F(p) = p(d)$ satisfies every hypothesis of Arrow's theorem. Then show that with exactly two alternatives and three voters, majority satisfies Pareto and IIA, returns a strict ranking and has no dictator.

*Solution.* The projection returns a ranking; if all voters rank $a$ above $b$, so does $d$; and $F(p)$'s comparison of $a$ and $b$ is $d$'s, which agrees in any two profiles that agree on that pair. It is dictatorial by definition: Arrow says the hypotheses allow nothing else. With two alternatives and an odd electorate, majority never ties, so it returns a strict ranking; unanimity of $a$ over $b$ gives three votes; IIA holds because there is only one pair. Voter 1 is not a dictator: at `ab`, `ba`, `ba` society ranks $b$ first; by symmetry no voter is. So “at least three distinct alternatives” cannot be dropped.

**Exercise 8.3.** Kemeny with an alphabetical tie-break returns a ranking on every profile. Find two profiles on which every voter compares $A$ and $C$ the same way, but this rule ranks them differently.

*Solution.* On the opening cycle the optimal rankings are `ABC`, `BCA` and `CAB` (week 14), and the tie-break returns `ABC`, with $A$ above $C$. In `ABC`, `BCA`, `BCA` the voters compare $A$ and $C$ as before ($A \succ C$, $C \succ A$, $C \succ A$). `BCA` scores $2 + 0 + 0 = 2$, and every other ranking scores more, so the rule returns `BCA`, with $C$ above $A$. These two profiles directly disprove IIA for this tie-broken rule.

*Where it stops.* The majority cycle refutes one candidate rule on one profile. Arrow's theorem is a statement about **every** rule on **all** profiles, so no list of counterexamples to particular rules proves it.

## Week 9. The Gibbard–Satterthwaite theorem

**Prerequisites.** Weeks 1 and 8. Lean: [`SocialChoiceFunction`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/GibbardSatterthwaite.lean#L86), [`IsOnto`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/GibbardSatterthwaite.lean#L96), [`IsStrategyProof`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/GibbardSatterthwaite.lean#L110).

**Goal.** State what a strategy-proof single-winner rule must be, and test each hypothesis. Read Nisan §9.2.4, Definitions 9.4 and 9.7 and Theorem 9.8 (p. 214), and Zwicker §2.8, Theorem 10 (draft).

A rule is [strategy-proof](../../blueprint/roadmap/GameTheory/social-choice/gibbard-satterthwaite-theorem/is-strategy-proof.md) when no single voter, with all other ballots fixed, can obtain an outcome that **their true ranking** prefers by reporting another ranking. Coalitions are not considered. [The theorem as proved](../../blueprint/roadmap/GameTheory/social-choice/gibbard-satterthwaite-theorem/gibbard-satterthwaite-general.md) says that with finitely many alternatives, at least three of them distinct, and finitely many voters, at least one, a strategy-proof rule that is [onto](../../blueprint/roadmap/GameTheory/social-choice/gibbard-satterthwaite-theorem/is-onto.md) always returns one fixed voter's top alternative.

**Exercise 9.1.** Use plurality with ties broken alphabetically. Voters' true rankings, which they initially report, are `ABC`, `BAC` and `CBA`. Find every voter who can gain by a unilateral change of ballot.

*Solution.* Each alternative has one first place, so $A$ wins the tie-break. Voter 1 already gets their top. Voter 2 already votes $B$ first, and any other ballot gives $B$ no extra first place, so $A$ or a worse alternative still wins. Voter 3, with true ranking `CBA`, prefers $B$ to $A$; reporting `BCA` or `BAC` gives $B$ two first places, so $B$ wins. Voter 3 is the only manipulator.

**Exercise 9.2.** Let $F$ always choose $A$, with three alternatives and at least one voter. Prove that $F$ is strategy-proof and nondictatorial, and say which hypothesis of the theorem fails.

*Solution.* No ballot change alters the outcome, so no voter gains. For any voter $d$, take the profile in which every voter reports `BAC`: $d$'s top is $B$, and $F$ chooses $A$, so $d$ is not a dictator. $F$ is not onto: $B$ and $C$ are never chosen.

*Where it stops.* The theorem concerns resolute rules, one deviating voter at a time and every profile. A rule with a smaller range, a restricted domain (week 10) or ties falls outside it; Zwicker §2.8.1 (draft) discusses the resoluteness hypothesis.

## Week 10. Restricting the domain instead of the range

**Prerequisites.** Weeks 2 and 9; a common linear axis. Lean: [`IsSinglePeaked`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/Black.lean#L96), [`MajorityPrefers`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/CondorcetCycle.lean#L43).

**Goal.** Recover transitive majorities by restricting which ballots may appear. Read Zwicker §2.9 (draft): Definition 14, condition (2.5), Theorems 21 (Black) and 22 (Sen).

A profile is [single-peaked](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/single-peakedness-and-borda/is-single-peaked.md) on a fixed axis if each voter has a peak and preference falls off strictly on both sides of it. With an odd electorate, [pairwise majority is then transitive](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/single-peakedness-and-borda/majority-prefers-trans-of-single-peaked.md).

**Exercise 10.1.** On the axis $A < B < C$, list the single-peaked rankings and the forbidden ones. Is the opening cycle single-peaked on this axis?

*Solution.* Peak $A$: `ABC`. Peak $B$: `BAC` and `BCA`. Peak $C$: `CBA`. The forbidden rankings `ACB` and `CAB` put the middle alternative $B$ last, a valley. The cycle contains `CAB`, so it is not single-peaked on this axis. In every allowed ranking the middle alternative is never last, which is Sen's never-bottom condition for this triple.

**Exercise 10.2.** Compute the majority relation of the single-peaked profile `ABC`, `BCA`, `CBA`, and compare its Condorcet winner with the median peak. Then compute the majority relation of `ABC`, `CBA`.

*Solution.* $B$ beats $A$ (`BCA`, `CBA`) and $C$ (`ABC`, `BCA`), and $C$ beats $A$ (`BCA`, `CBA`): the ranking `BCA`. The peaks are $A$, $B$, $C$, with median $B$, the Condorcet winner. In `ABC`, `CBA`, both single-peaked, every margin is 0: the strict majority relation is empty. It is incomplete, and vacuously transitive.

**Exercise 10.3.** Prove that $\{\texttt{ABC}, \texttt{BAC}, \texttt{BCA}, \texttt{CBA}\}$ is a largest set of rankings of three alternatives on which every odd profile has a transitive majority.

*Solution.* By Black's theorem the four single-peaked rankings work. The six rankings split into the two cyclic triples $\{\texttt{ABC}, \texttt{BCA}, \texttt{CAB}\}$ and $\{\texttt{ACB}, \texttt{CBA}, \texttt{BAC}\}$. Removing one ranking from all six leaves the other triple whole, and three voters holding one cyclic triple produce a majority cycle (week 2, up to relabeling). So no five rankings work.

*Where it stops.* The restriction is on ballots, so voters still choose freely within it. Black's theorem needs the odd electorate; for an even one, 10.2 shows ties, so the majority relation need not be a ranking.

## Week 11. Manipulation as a decision problem

**Prerequisites.** Weeks 3 and 9; single-voter deviations. Lean: [`greedyManipulation`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/GreedyManipulation.lean#L113), [`ScoreWinner`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/GreedyManipulation.lean#L84).

**Goal.** Fix the decision problem before trying to solve or reduce it. Read Bartholdi, Tovey and Trick, §3 (pp. 229–230); Zwicker §2.2.1, Definition 3 (draft); and Conitzer, Sandholm and Lang, Definition 1 (p. 8) and the paragraph after Definition 2 (p. 9).

Two problems share the word “manipulation”. In Bartholdi, Tovey and Trick one voter, with every other ballot known, asks whether some ranking makes a target **a** winner, a co-winner. Their greedy algorithm puts the target first and fills each next place with any alternative whose placement there does not prevent the target from winning. For Borda this succeeds [exactly when some ballot of the added voter makes the target a co-winner](../../blueprint/roadmap/GameTheory/social-choice/manipulating-an-election/greedy-manipulation-borda-iff.md); that statement is about correctness only, not running time. In Conitzer, Sandholm and Lang a coalition with known **weights** asks whether some ballots make the target win, and a tie for first counts as failure.

**Exercise 11.1.** Under Borda, one other voter reports `ABC`. Run the greedy algorithm for target $C$ with alternatives tried in the order $A$, $B$, and decide both the co-winner and the unique-winner question.

*Solution.* Place $C$ first. Trying $A$ second gives `CAB`, where $A$ scores $2 + 1 = 3 > 2 = C$'s score: rejected. Trying $B$ second gives `CBA`, where $B$ scores $1 + 1 = 2 \le 2$: accepted, and $A$ goes last. The ballot `CBA` gives scores $2, 2, 2$, so $C$ is a co-winner. $C$ is never the unique winner: with $C$ first the ballot is `CAB`, giving $A$ 3, or `CBA`, giving $A$ and $B$ 2 each, against $C$'s 2; with $C$ lower, $C$ scores at most 1 while $A$ scores at least 2.

**Exercise 11.2.** Under veto (each voter gives one point to every alternative except their last), two sincere voters cast `ABC` and `BAC` with weight 1 each. A coalition with weights $\{3, 3\}$, and then with weights $\{2, 3\}$, wants $C$ to win outright. Decide each case, giving ballots for a yes.

*Solution.* The sincere voters give $A$ 2, $B$ 2, $C$ 0. A coalition ballot that does not veto $C$ gives $C$ its weight, plus points to whichever of $A$, $B$ it does not veto; vetoing $C$ never helps. With $\{3, 3\}$, cast `ACB` (vetoing $B$) and `BCA` (vetoing $A$): $A = 5$, $B = 5$, $C = 6$. With $\{2, 3\}$, $C$ gets 5; if weight $x$ vetoes $B$, then $A = 2 + x$ and $B = 2 + (5 - x)$ with $x \in \{0, 2, 3, 5\}$, and $A < 5$, $B < 5$ need $x < 3$ and $x > 2$. The best possible is a tie at 5, which the tie convention after Definition 2 rejects; as a co-winner question the answer would be yes.

*Where it stops.* The greedy theorem speaks about one unweighted voter and co-winning. Weighted coalitions with ties counted as failure are a different problem, the one of week 12. A certificate for veto need not put the target first; it only must not put it last.

## Week 12. NP-completeness of weighted coalitional manipulation under veto

**Prerequisites.** Week 11; bitstrings and Karp reductions. Lean: [`partitionDec`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/CSLibExt/Computability/Complexity/Karp/Partition.lean#L35), [`partition_npComplete`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/CSLibExt/Computability/Complexity/Karp/PartitionComplete.lean#L38), [`PolyManyOneRed`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/CSLibExt/Computability/Complexity/Defs.lean#L40).

**Goal.** Prove the published claim for veto with three candidates, not just an instance of it. Read Conitzer, Sandholm and Lang, Definition 3, Theorem 6 and Corollary 1 (p. 15).

**The problem.** Input: candidates $A$, $B$, $C$; an ordered list of sincere rankings with natural-number weights; a list of coalition weights; a designated target (called $A$ below, after relabeling); all weights in binary. Question: can each coalition member cast a ranking so that $A$'s veto score is **strictly** larger than every other candidate's?

**A reduction from PARTITION.** Given $w_1, \ldots, w_t$ with $T = \sum_i w_i$, output: sincere `BCA` with weight $T$, `ACB` with weight 1 and `ABC` with weight 1; coalition weights $2w_1, \ldots, 2w_t$. This is a Karp construction in the style of the proof of Theorem 6, specialized to veto; its constants are not the paper's.

*Correctness.* The sincere ballots give $A$ 2, $B$ $T + 1$ and $C$ $T + 1$. Replacing a coalition member's veto of $A$ by a veto of $B$ raises $A$ by that member's weight, lowers $B$ by it and leaves $C$ unchanged, so assume no member vetoes $A$. If total weight $x$ vetoes $C$, then $A = 2 + 2T$, $B = T + 1 + x$ and $C = T + 1 + (2T - x)$. $A$ wins strictly exactly when $x < T + 1$ and $2T - x < T + 1$, that is $x = T$. Since $x$ is twice the sum of the members' original weights vetoing $C$, this happens exactly when some sub-collection of the $w_i$ sums to $T/2$. When $T = 0$, including the empty list, $A$ already wins 2 to 1 to 1, and PARTITION also answers yes, with the empty part. When $T$ is odd, $x$ is even, so both answers are no.

*Size and membership.* Doubling adds one bit per weight, and $T$ is written once, in binary. Writing the sincere weight $T$ as $T$ separate unit ballots would make the output exponentially longer than the input. The problem is in NP: a certificate names one ranking per coalition member, and checking it takes three sums of binary numbers. The encoded reduction sends a word with invalid framing to a no-coalition election with scores 2–2–2: the target loses. A noncanonical but decodable payload follows its decoded value, not the malformed branch.

**Exercise 12.1.** Apply the reduction to $(1, 1, 2)$ and to $(1, 3)$; both total 4. Decide each output instance directly.

*Solution.* Both give sincere `BCA` weight 4, `ACB` 1 and `ABC` 1, so $A = 2$, $B = C = 5$. For $(1,1,2)$ the coalition weights are $2, 2, 4$: the member of weight 4 vetoes $C$ and the two of weight 2 veto $B$, so $x = 4$, giving $A = 10$, $B = 9$, $C = 9$. This matches the partition $\{2\}, \{1, 1\}$. For $(1,3)$ the weights are 2 and 6, so $x \in \{0, 2, 6, 8\}$, never 4: no manipulation, and indeed no sub-collection of $(1, 3)$ sums to 2.

**Exercise 12.2.** Replace “strictly larger” by “at least as large” and apply the reduction to $(1)$.

*Solution.* Sincere `BCA` with weight 1, `ACB` and `ABC` give $A = B = C = 2$. The single coalition member, of weight 2, vetoes $B$: $A = 4$, $B = 2$, $C = 4$. $A$ is a co-winner, but $(1)$ has no partition. The tie convention is part of the problem; with co-winning the reduction is wrong.

*Where it stops.* The theorem concerns three candidates, weights and coalitions. With unweighted ballots or a single manipulator the problem changes (week 11).

## Week 13. Bounded axiom discovery

**Prerequisites.** Weeks 2 and 7; finite functions and permutations. Lean: [`ruleTableEquiv`](https://github.com/facebookresearch/atlas-lean/blob/4b2508860250ab5cc326e67f95328f74136e56b6/MathlibExt/GameTheory/SocialChoice/BinaryRuleTables.lean#L175), [`tableIndexEquiv`](https://github.com/facebookresearch/atlas-lean/blob/4b2508860250ab5cc326e67f95328f74136e56b6/MathlibExt/GameTheory/SocialChoice/BinaryRuleTables.lean#L202).

**Goal.** Encode a small space of rules completely, so that an exhaustive search decides which rules satisfy given axioms. Read Endriss, slide 3: a variable $p_{r,x}$ says that $x$ is elected at profile $r$.

Fix two alternatives $x$, $y$ and three **labeled** voters, each preferring $x$ or $y$ strictly. A profile is a bit triple $(b_1, b_2, b_3)$, with $b_i = 1$ when voter $i$ prefers $x$; there are 8 profiles. A rule returns $x$ or $y$ at each, so there are $2^8 = 256$ rules. Encode a rule as the 8-bit number whose bit $4b_1 + 2b_2 + b_3$ is 1 exactly when $x$ wins; decoding a number back to a rule inverts this, so the codes enumerate every rule, symmetric or not. Anonymity: the result depends only on the number of $x$-voters. Neutrality: swapping $x$ and $y$ on every ballot swaps the result. Monotonicity: if one voter switches from $y$ to $x$, an $x$ result stays $x$.

**Exercise 13.1.** Count the anonymous, the neutral and the monotone rules, and find all rules satisfying all three.

*Solution.* An anonymous rule is a function of the count $k \in \{0,1,2,3\}$: $2^4 = 16$. The 8 profiles form 4 complementary pairs and a neutral rule is fixed by one value per pair: $2^4 = 16$. Monotone rules are the monotone Boolean functions of three variables, 20 of them. Anonymous and neutral means $f(3 - k) = 1 - f(k)$, fixed by $f(0)$ and $f(1)$: 4 rules, with codes 23, 105, 150 and 232. Monotone in $k$ forces $f(0) \le f(1) \le f(2) \le f(3)$, leaving $f = (0, 0, 1, 1)$, code 232, whose truth table in profile order $0, \ldots, 7$ is $y, y, y, x, y, x, x, x$: majority, and nothing else.

**Exercise 13.2.** (a) Show that the projection to voter 1, $f(b) = b_1$, is neutral and monotone but not anonymous. (b) With two voters instead of three, show that no rule is both anonymous and neutral.

*Solution.* (a) Its code is 240: in the displayed most-significant-bit-first tuple, voter 1 corresponds to Lean index `2 : Fin 3`. The projection onto Lean index `0` instead reads the low bit and has code 170. Swapping all ballots flips $b_1$ and hence the result; raising any voter cannot lower $b_1$. The profiles $(1,0,0)$ and $(0,0,1)$ have the same count but results $x$ and $y$. (b) At the split profile $(x, y)$, anonymity gives $f(x,y) = f(y,x)$, while neutrality says $f(y,x)$ is the opposite of $f(x,y)$.

*Where it stops.* The search covers one finite space: three voters, strict binary ballots, resolute results. It says nothing about May's theorem, which allows indifference and any finite electorate, or about Arrow's. Grouping rules by anonymity before searching would have hidden the projection of 13.2(a).

## Week 14. Capstone: the committee's answer, and a frontier question

**Prerequisites.** Weeks 2, 3, 5, 6, 8 and 13. Lean: [`condorcetProfile`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/CondorcetCycle.lean#L75), [`kemenyAgreement`](https://github.com/facebookresearch/atlas-lean/blob/70223e8d3c77d0418db2bca0dea9b1715735f9a1/MathlibExt/GameTheory/SocialChoice/KemenyAgreement.lean#L213), [`IsKemenyRanking`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/VotingRules.lean#L155).

**Goal.** Answer the course question on the opening profile, using weeks 2, 3, 5, 6, 8 and 13, and place it next to an open problem. The profile is the [Condorcet profile](../../blueprint/roadmap/GameTheory/social-choice/voting-rules-and-majority-relations/condorcet-paradox-a-majority-cycle/condorcet-profile.md) `ABC`, `BCA`, `CAB`.

**Exercise 14.1.** For each of the six rankings compute its total agreement with the profile, out of $3 \binom{3}{2} = 9$. List all maximizers, and prove the table is exhaustive.

*Solution.* Each pair is split 2 to 1 (week 2). A ranking earns 2 on a pair where it follows the majority and 1 where it does not, so its agreement is $3 + k$, where $k$ is the number of pairs on which it follows the majority. A ranking is transitive and the majority relation is a cycle, so $k \le 2$; $k = 2$ exactly for the rotations `ABC`, `BCA`, `CAB`, which score $5/9$, and `ACB`, `BAC`, `CBA` follow one majority edge each and score $4/9$. There are $3! = 6$ rankings, so the table covers all of them. By week 5 the three rotations are exactly the Kemeny rankings, each with Kemeny score 4.

**Exercise 14.2.** Under the alphabetical priority, the least optimal ranking is `ABC`, with top $A$. Show that reversing the priority to $C$, $B$, $A$ selects another optimal ranking, and that no scores or margins change.

*Solution.* Comparing optimal rankings by their first alternative under the priority $C, B, A$ selects `CAB`, with top $C$. The agreement table and the margins depend only on the ballots, not on the priority. By Exercise 3.2(b), an anonymous rule that returns one ranking or one winner here cannot also be neutral. Choosing candidate priorities in advance breaks neutrality; taking a named voter’s priorities instead can preserve neutrality but sacrifices anonymity.

*The committee's answer.* Report the tie: three rankings are equally best, each agreeing with the ballots on 5 of 9 comparisons, and any single report that preserves voter anonymity needs a stated non-neutral tie-break. A cleverer rule does not escape: the cycle shows that majority is intransitive on **one** profile, while Arrow's theorem (week 8) says that **every** rule meeting pairwise Pareto and IIA on **all** profiles is a projection. Kemeny with a tie-break gives up IIA (Exercise 8.3).

### Dated frontier: largest Condorcet domains (12 January 2026)

Week 10 restricted ballots to keep odd majorities transitive. A set $D$ of rankings is a Condorcet domain when every profile with an odd number of voters, each casting a ranking from $D$, has a transitive majority relation. How large can $D$ be on $n$ labeled alternatives? Karpov, Markström, Riis and Zhou (arXiv:2601.07336v1, 12 January 2026) state in the abstract that the exact maximum is known only for $n \le 8$, and in §1 that the maximum for $n = 8$ is 224, determined in earlier work they cite. For $n = 9$ they report a domain of size 492 (Table 1 in §6; Table 4 in §8): a lower bound, not a proof of optimality. The [Atlas page](../../blueprint/roadmap/GameTheory/social-choice/maximum-size-of-condorcet-domains.md) records the question without asserting its present status.

**Exercise 14.3.** On nine alternatives with axis $1 < 2 < \cdots < 9$: (a) prove that there are $2^8 = 256$ single-peaked rankings, and conclude that the maximum is at least 256; (b) prove that any two rankings form a Condorcet domain; (c) prove that a set containing three rankings whose restrictions to some triple are $abc$, $bca$, $cab$ is not a Condorcet domain.

*Solution.* (a) In a single-peaked ranking the last-ranked alternative is farthest from the peak on its side, so it is 1 or 9; deleting it leaves a single-peaked ranking of the remaining interval, and placing an endpoint last below a single-peaked ranking of the other $n - 1$ alternatives gives a single-peaked ranking. So for $n \ge 2$ the rankings ending in 1 and those ending in $n$ each correspond one to one with the single-peaked rankings of an interval of $n - 1$ alternatives; the count satisfies $s(1) = 1$ and $s(n) = 2s(n-1)$, and $s(9) = 2^8$. By Black's theorem (week 10) these rankings form a Condorcet domain. (b) With two ballot types and an odd electorate one type has a strict majority, and the majority relation is that ranking. (c) Majority between two alternatives depends only on how voters order those two, so the three-voter profile made of those rankings has a majority cycle on the triple (week 2). The bound 256 is far below 492: it is a partial construction, not a determination of the maximum for nine.

## Lean reading index

Each link opens the declaration at the revision used for its check. Links at `94ece870` are to the audited main revision. Links at other revisions below refer to checked candidates under review, not a claim that they have landed on main. The capstone uses the same profile and scores as the general results.

- **Ballots and tallies:** [`Profile`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/Arrow.lean#L74), [`condorcet_cycle`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/CondorcetCycle.lean#L143).
- **Scores and Condorcet consistency:** [`winners_copelandScore_of_isCondorcetWinner`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/CondorcetConsistency.lean#L153), [`isKemenyRanking_top_of_isCondorcetWinner`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/CondorcetConsistency.lean#L170).
- **Agreement and reinforcement:** [`kemenyScore_add_kemenyAgreement`](https://github.com/facebookresearch/atlas-lean/blob/70223e8d3c77d0418db2bca0dea9b1715735f9a1/MathlibExt/GameTheory/SocialChoice/KemenyAgreement.lean#L247), [`isKemenyRanking_iff_forall_kemenyAgreement_le`](https://github.com/facebookresearch/atlas-lean/blob/70223e8d3c77d0418db2bca0dea9b1715735f9a1/MathlibExt/GameTheory/SocialChoice/KemenyAgreement.lean#L257), [`kemenyRankings_sumElim`](https://github.com/facebookresearch/atlas-lean/blob/70223e8d3c77d0418db2bca0dea9b1715735f9a1/MathlibExt/GameTheory/SocialChoice/KemenyAgreement.lean#L324).
- **May:** [`may_majority_iff`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/MayMajority.lean#L130), [`may_single_change_iff`](https://github.com/facebookresearch/atlas-lean/blob/e38effca02cde039a2bd45dbfb8957ca574d703d/MathlibExtTest/GameTheory/SocialChoice/OrdinalBoundaries.lean#L31).
- **Arrow:** [`isPareto_iff_unanimous_of_isIIA`](https://github.com/facebookresearch/atlas-lean/blob/bf780272dc1fd74589f0c88b90b49e424fa14d04/MathlibExt/GameTheory/SocialChoice/ArrowUnanimity.lean#L36), [`isDictator_iff_eq_ballot`](https://github.com/facebookresearch/atlas-lean/blob/bf780272dc1fd74589f0c88b90b49e424fa14d04/MathlibExt/GameTheory/SocialChoice/ArrowUnanimity.lean#L49), [`arrow_impossibility_arbitrary_alternatives`](https://github.com/facebookresearch/atlas-lean/blob/0524dbccbab1c2838791171ec2040f6d13e60285/MathlibExt/GameTheory/SocialChoice/ArrowArbitraryAlternatives.lean#L182).
- **Gibbard–Satterthwaite and restrictions:** [`gibbard_satterthwaite_general`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/GibbardSatterthwaite.lean#L692), [`constant_choice_boundary`](https://github.com/facebookresearch/atlas-lean/blob/e38effca02cde039a2bd45dbfb8957ca574d703d/MathlibExtTest/GameTheory/SocialChoice/OrdinalBoundaries.lean#L49), [`isCondorcetDomain_of_singlePeaked`](https://github.com/facebookresearch/atlas-lean/blob/bd62713f691d3c466652b5b5c2af24a6f1d46947/MathlibExt/GameTheory/SocialChoice/CondorcetDomain.lean#L43).
- **One manipulator versus a coalition:** [`greedyManipulation_borda_iff`](https://github.com/facebookresearch/atlas-lean/blob/94ece870a2df1888045955a872d11be5df4d69f3/MathlibExt/GameTheory/SocialChoice/GreedyManipulation.lean#L847), [`partitionToVeto_iff`](https://github.com/facebookresearch/atlas-lean/blob/fe69913da9aa8cfd75e71420d5cca7580d5c22a4/CSLibExt/GameTheory/VetoPartition.lean#L254), [`isPolyTime_vetoMap`](https://github.com/facebookresearch/atlas-lean/blob/43abd23976489067c7b761d81a369597ec8ba36f/CSLibExt/Computability/Complexity/Karp/VetoManipulationHardnessMap.lean#L120).
- **Bounded search:** [`check_iff`](https://github.com/facebookresearch/atlas-lean/blob/4b2508860250ab5cc326e67f95328f74136e56b6/MathlibExt/GameTheory/SocialChoice/BinaryRuleTables.lean#L291), [`filter_check_allTables`](https://github.com/facebookresearch/atlas-lean/blob/4b2508860250ab5cc326e67f95328f74136e56b6/MathlibExt/GameTheory/SocialChoice/BinaryRuleTables.lean#L313), [`axioms_iff_eq_majority`](https://github.com/facebookresearch/atlas-lean/blob/4b2508860250ab5cc326e67f95328f74136e56b6/MathlibExt/GameTheory/SocialChoice/BinaryRuleTables.lean#L322).
- **Capstone:** [`cycle_agreement_eq_table`](https://github.com/facebookresearch/atlas-lean/blob/8d92356af19a181b06a92bae0a36342d2f794426/MathlibExtTest/GameTheory/SocialChoice/CyclicRankAggregation.lean#L508), [`cycle_isKemenyRanking_iff`](https://github.com/facebookresearch/atlas-lean/blob/8d92356af19a181b06a92bae0a36342d2f794426/MathlibExtTest/GameTheory/SocialChoice/CyclicRankAggregation.lean#L557), [`tieBreak_changes_selection_only`](https://github.com/facebookresearch/atlas-lean/blob/8d92356af19a181b06a92bae0a36342d2f794426/MathlibExtTest/GameTheory/SocialChoice/CyclicRankAggregation.lean#L633), [`kemenySelect_eq`](https://github.com/facebookresearch/atlas-lean/blob/8d92356af19a181b06a92bae0a36342d2f794426/MathlibExtTest/GameTheory/SocialChoice/CyclicRankAggregation.lean#L615), [`kemenySelect_spec`](https://github.com/facebookresearch/atlas-lean/blob/8d92356af19a181b06a92bae0a36342d2f794426/MathlibExtTest/GameTheory/SocialChoice/CyclicRankAggregation.lean#L621).

The numerical veto reduction and its polynomial-time encoder are distinct proofs. Neither, alone or together, is a proof of NP membership; the membership direction also needs a polynomial verifier or a reduction to a problem in NP. The extremal question above is not assumed by any module.
