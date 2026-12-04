# Week 14. Encoding, computation and the research boundary

"Compute the Shapley value" is not one problem. Given a table of $2^n$ worths it is a sum you can do; given a weighted graph it is half a degree; given a quota and binary vote counts, even deciding whether one player has any power at all is NP-complete. This week separates the representations, proves what can be proved by hand, and labels the rest: what is cited from the literature, what ATLAS records as a wanted statement, and what is open.

**Objectives.** After this week you can state a computational question about a game together with its input representation, compute Shapley payoffs of a weighted graph exactly, give a polynomial certificate and a pseudo-polynomial algorithm for positive power, and label each complexity claim as proved, cited, wanted or open.

**Uses.** The subset formula (5.3), positive power and swings (12.6), and the capstone games (Week 13).

**Sources.** AGT §15.6.1, p. 403 and its footnote 4 (the formula has exponentially many terms); DP §1 (graph games), Theorem 1 (p. 259), Lemmas 1–3 and Theorems 2–3 (pp. 259–261); MM §2 (pp. 305–306) and §4, problem SS1 and Theorem 3 with its proof (p. 309); Cook §1, "Problem Statement" (definitions of P and NP, $\mathrm{P} \subseteq \mathrm{NP}$, and the question, pp. 1–2) and §2, Definitions 3–4 and Proposition 1 (polynomial-time many-one reducibility, NP-completeness, and "if $L$ is NP-complete and $L \in \mathrm{P}$, then P = NP", pp. 4–5); the Clay Mathematics Institute's [Millennium Prize Problems page](https://www.claymath.org/millennium-problems/), consulted 2026-12-04.

## Four representations of a game

| Representation | Input | Length |
| --- | --- | --- |
| **Table** | $v(S)$ for each of the $2^n - 1$ nonempty $S$ | at least $2^n - 1$ numbers |
| **Oracle** | a procedure answering "what is $v(S)$?" | measured by the number of queries |
| **Weighted vote** $[q; w]$ | $n$ nonnegative integer weights and a quota, in binary | $\sum_i \ell(w_i) + \ell(q)$ bits, plus separators |
| **Weighted graph** | integer edge weights $w_{ij}$ on $n$ vertices (DP §1) | polynomial in $n$ and the weights' bit lengths |

Here $\ell(m) = \max(1, \lceil \log_2 (m + 1) \rceil)$ is the number of binary digits of a nonnegative integer $m$; a weight $0$ takes one bit. The same game can have exponentially different lengths in different representations: a weighted vote or a graph on $n$ players takes polynomially many bits in $n$ and the numbers' bit lengths, while its table has $2^n - 1$ entries. Complexity claims are about a representation, never about "the game".

## What can be proved by hand

> **Fact 14.1 (course exercise).** From a table, all $n$ Shapley payoffs can be computed with $O(n\, 2^n)$ arithmetic operations, polynomially many in the table's length.

> **Fact 14.2 (course exercise).** In the oracle model, every deterministic algorithm that computes $\varphi_1(v)$ exactly for every game on $N$ queries all $2^n - 1$ nonempty coalitions when run on the zero game.

The reason is that every nonempty coalition carries a nonzero coefficient in $\varphi_1$: $w(n, |S|) > 0$ if $1 \in S$ and $-w(n, |S| + 1) < 0$ if $1 \notin S$, where $w$ is the Shapley weight of Week 5. This is a statement about exact computation; the course makes no claim about approximate computation. Facts 14.1 and 14.2 are exercises about the representations, not results the rest of the course depends on.

> **Theorem 14.3 (ATLAS; DP Theorem 1).** In the graph game, $\varphi_i$ is half the total weight of the edges at $i$. Negative weights are allowed.

This is `MathlibExt.GameTheory.GraphGame.WeightedGraph.shapleyFormula_toGame`: `shapleyFormula G.toGame = G.halfDegree`, where `halfDegree G i` is $(\sum_j w_{ij})/2$ (**ATLAS**). With an edge list it takes $O(n^2)$ operations, as DP observe on p. 259; it is an exact guarantee for this succinct representation.

> **Theorem 14.4 (ATLAS; DP Lemmas 1–2).** The graph game has a nonempty core if and only if every cut has nonnegative weight, and then the Shapley payoff is in the core.

These are `MathlibExt.GameTheory.GraphGame.WeightedGraph.exists_isCoreAllocation_iff` and `MathlibExt.GameTheory.GraphGame.WeightedGraph.isCoreAllocation_shapleyFormula_iff`, combined in `MathlibExt.GameTheory.GraphGame.WeightedGraph.solution_concepts` (**ATLAS**).

> **Proposition 14.5 (course proof).** Deciding, for $[q; w]$ in binary and a player $i$, whether $\varphi_i > 0$ is in NP: a swing $S$ (Theorem 12.6) is a certificate of $n$ bits, checked by adding at most $n$ of the input numbers and comparing the sum with $q - w_i$ and $q$, in time polynomial in the input length.

That a swing certifies positive power is `MathlibExt.GameTheory.WeightedVoting.shapleyFormula_weightedGame_pos_iff_exists_coalition` (**ATLAS**); the running-time claim has a written proof only.

> **Proposition 14.6 (course proof).** Let $L$ be the input length in bits. The same question can be decided with $O(nq)$ additions and comparisons, and $O(L + nq\,\ell(q))$ bit operations in total: first discard every other player with $w_j \ge q$, then compute the set of subset sums of the remaining weights below $q$ one player at a time, and test whether one lies in $[q - w_i, q)$.

The discarding step is sound because a swing has total weight below $q$ and weights are nonnegative, so it contains no player with $w_j \ge q$; it costs $O(L)$ bit operations, since comparing $w_j$ with $q$ reads both numbers once, and afterwards every remaining weight has at most $\ell(q)$ bits and every intermediate sum is below $2q$. Without the discarding step the bound would have to charge for additions of arbitrarily long weights. Proposition 14.6 is *pseudo-polynomial*: $q$ can be as large as $2^{\ell(q)}$, exponential in the input's bit length. Enumerating the $n!$ orders, or the $2^{n-1}$ coalitions, is exponential in $n$. Neither is a polynomial-time algorithm for binary input.

## What is cited, wanted and open

> **Theorem 14.7 (cited: MM Theorem 3).** SS1 is NP-complete. SS1: given nonnegative integers $q, w_1, \dots, w_n$ with $w_1 \ge w_2 \ge \dots \ge w_n$ and $q = \lfloor \tfrac12 \sum_i w_i \rfloor + 1$, is the raw Shapley–Shubik index of player $n$ positive?

The restriction matters: hardness holds even for the strict-majority quota and even when the player asked about has the smallest weight. MM's proof (p. 309) reduces from PARTITION: from positive integers $a_1, \dots, a_k$ with even sum it builds $n = k + 1$ players with $w_i = a_i$ and $w_n = 1$, so every weight is positive, and player $n$ has a swing exactly when some subset of the $a_i$ sums to half the total.

> **ATLAS wanted.** `MetaMathlibExt.Complexity.NPComplete.ShapleyShubikVotingPower.shapleyShubikVotingPower_npComplete` in [ShapleyShubikVotingPowerWanted.lean](../../../WantedExt/Complexity/NPComplete/ShapleyShubikVotingPowerWanted.lean) states, without proof, that SHAPLEY-SHUBIK VOTING POWER is NP-complete, citing Garey and Johnson [MS8] and MM Theorem 3. Its instances differ from SS1: at least one voter, every weight positive, any positive quota, and the question is about the first voter; bitstrings are decoded with the repository's canonical encoding.

> **Proposition 14.8 (course proof, from Theorem 14.7 and Cook's Proposition 1).** There is a deterministic polynomial-time algorithm for SS1 if and only if P = NP. The same holds for the unrestricted positive-power question of Proposition 14.5.

> **Open (Cook §1; Clay, as of 2026-12-04).** Whether P = NP. Cook's problem description defines P as the languages accepted by a polynomial-time Turing machine and NP by polynomial-time checking relations, and states the problem as "Does P = NP?". The Clay Mathematics Institute lists P vs NP under "Unsolved problems" on its Millennium Prize Problems page as consulted on 2026-12-04.

So the exact frontier for positive power in binary weighted voting games is: NP-complete (cited), therefore in deterministic polynomial time if and only if P = NP (proved here from the citation), and whether P = NP is open (dated). None of these is a claim that the problem is or is not in P. The complexity statements in this lesson (NP membership, running times, NP-completeness and the equivalence with P = NP) are written or cited mathematics; the ATLAS Lean results used here are the swing characterization, the graph identities, and the wanted statement, which has no proof.

> **Cited (DP Lemma 3, Theorems 2–3).** For graph games with integer weights, deciding whether some cut is negative is NP-complete, so deciding whether the core is empty, or whether a given imputation or the Shapley value is outside it, is NP-complete. With nonnegative weights these questions are decidable in polynomial time.

| Representation | Shapley payoffs | Is the core empty? | Does player $i$ have positive power? |
| --- | --- | --- | --- |
| Table | $O(n 2^n)$ operations (14.1, course exercise) | not treated | by 14.1 |
| Oracle | needs all $2^n - 1$ queries (14.2, course exercise) | not treated | not treated |
| Weighted graph | half-degrees (14.3, **ATLAS**) | NP-complete (DP, cited); polynomial with nonnegative weights (DP, cited) | not a voting game |
| Weighted vote, binary | not treated | not treated | NP-complete even for SS1 (MM, cited; **ATLAS wanted** in another form); swing characterization (12.6, **ATLAS**); pseudo-polynomial (14.6, course proof); in P iff P = NP (14.8, course proof); P vs NP **open** (2026-12-04) |

## Exercises

1. **(a)** Let $k = 60$ and $G = [2^k + 1; 2^k, 2^k, 1]$. How many bits does the input take? How large a table would Proposition 14.6 build? Find every player's power by reasoning about swings.
2. **(a)** Triangle with $w_{12} = 3$, $w_{13} = 3$, $w_{23} = -4$. Compute the half-degrees, find a negative cut, and list every coalition that rejects the Shapley payoff.
3. **(a)** Triangle with $w_{12} = 2$, $w_{13} = 2$, $w_{23} = -1$. Show every cut is nonnegative, so the Shapley payoff is in the core, although the game is not convex (Week 11, Exercise 6).
4. **(b)** For equal weights $[q; 1, \dots, 1]$ with $1 \le q \le n$, find every player's power. What happens for $q > n$?
5. **(b)** Apply MM's reduction to the PARTITION instances $(3, 1, 1, 1)$ and $(3, 3, 2)$: write the SS1 instance, check its quota is the strict-majority quota, and decide whether player $n$ has positive power.
6. **(c)** Prove Propositions 14.5 and 14.6, including both cost bounds of 14.6.
7. **(c)** Prove Fact 14.2.
8. **(c)** Prove Proposition 14.8 from Theorem 14.7 and Cook's definitions. Which direction uses NP-hardness and which uses NP membership?
9. **(c)** A classmate argues: "Positive power can be decided in $O(nq)$ time, so it is in P, so P = NP by Matsui and Matsui." Find the error.

## Solutions

1. Three numbers of about $61$ bits each and a quota of $61$ bits: under $250$ bits. Proposition 14.6 would track subset sums up to $2^{60}$. By hand: player 3 has the swing $\{1\}$ (weight $2^{60}$, and $2^{60} \le 2^{60} < 2^{60} + 1$); player 1 has the swing $\{2\}$; player 2 has $\{1\}$. Pivot counting: 1 is pivotal in $(2, 1, 3)$ and $(3, 1, 2)$, 2 in $(1, 2, 3)$ and $(3, 2, 1)$, 3 in $(1, 3, 2)$ and $(2, 3, 1)$. Every player has power $1/3$: the votes are wildly unequal and the power is equal.
2. Half-degrees: $\varphi_1 = (3 + 3)/2 = 3$, $\varphi_2 = (3 - 4)/2 = -1/2$, $\varphi_3 = -1/2$; total $2$, the total edge weight. The cut $\{2\}$ has weight $3 - 4 = -1 < 0$ (and so does $\{3\}$, and their complements). The excess of $S$ at the half-degree payoff is $-\tfrac12$ times its cut weight (DP p. 259), so the rejecting coalitions are $\{2\}$, $\{3\}$, $\{1, 2\}$ and $\{1, 3\}$, each with gap $1/2$; for instance $v(\{1, 3\}) = 3 > 5/2$. By Theorem 14.4 the core is empty.
3. Cuts: $\{1\}$: $4$; $\{2\}$: $2 - 1 = 1$; $\{3\}$: $1$; the other nonempty proper coalitions are complements with the same cut weights. All nonnegative, so $\varphi = (2, 1/2, 1/2)$ is in the core. Not convex: $\Delta_2(\varnothing) = 0 > -1 = \Delta_2(\{3\})$. Theorem 14.4 needs no convexity.
4. All players are interchangeable, so by SYM and EFF each has power $1/n$. For $q > n$ no coalition wins, $v \equiv 0$, everyone is null with power $0$, and $[q; 1, \dots, 1]$ is not a simple game.
5. $(3, 1, 1, 1)$: sum $6$; players with weights $3, 1, 1, 1$ and $w_n = 1$; $w(N) = 7$ and $q = 3 + 1 = 4 = \lfloor 7/2 \rfloor + 1$. The swing $\{3\}$ has $q - 1 \le 3 < q$, so player $n$ has positive power, matching the partition $\{3\} \mid \{1, 1, 1\}$. $(3, 3, 2)$: sum $8$, $w(N) = 9$, $q = 5 = \lfloor 9/2 \rfloor + 1$; a swing needs weight exactly $4$ among $\{3, 3, 2\}$, and the subset sums are $0, 2, 3, 5, 6, 8$: no swing, zero power, and no partition.
6. 14.5: a swing $S \subseteq N \setminus \{i\}$ is a bit vector; checking $q - w_i \le w(S) < q$ takes at most $n$ additions of input numbers, whose sum has at most $\max_j \ell(w_j) + \ell(n)$ bits, and two comparisons. By Theorem 12.6 a swing exists iff $\varphi_i > 0$. 14.6: discard each $j \ne i$ with $w_j \ge q$, at a cost of $O(\ell(w_j) + \ell(q))$ bit operations each and $O(L)$ in all; no swing contains such a player. Let $R = \{0\}$ and, for each remaining $j \ne i$ in turn, $R \leftarrow R \cup \{r + w_j : r \in R,\ r + w_j < q\}$. Every $r \in R$ is below $q$ and every remaining $w_j$ is below $q$, so each candidate $r + w_j$ is below $2q$. Each step handles at most $q$ values, so there are at most $nq$ additions and comparisons, each on numbers of at most $\ell(q) + 1$ bits, so $O(nq\,\ell(q))$ bit operations after the discarding step. By induction $R$ is the set of subset sums below $q$ of the players processed so far; at the end, answer yes iff some $r \in R$ has $r \ge q - w_i$.
7. Let $A$ be such an algorithm and suppose that on the zero game it never queries some nonempty $S$. Let $e_S$ be the game with worth $1$ on $S$ and $0$ elsewhere; it is normalized since $S \ne \varnothing$. On $e_S$, $A$ asks the same first question as on the zero game and gets the same answer, $0$, and by induction it asks the same questions, gets the same answers and returns the same output, $\varphi_1(0) = 0$. But by the subset formula $\varphi_1(e_S)$ is the coefficient of $v(S)$ in $\varphi_1$, which is $w(n, |S|) > 0$ if $1 \in S$ and $-w(n, |S| + 1) < 0$ if $1 \notin S$. So $A$ errs on $e_S$, a contradiction.
8. If P = NP: SS1 is in NP (MM's certificate, or Proposition 14.5), so it is in P. Conversely, if SS1 is in P, then SS1 is an NP-complete language in P (Theorem 14.7, with NP-completeness in the sense of Cook's Definition 4), so P = NP by Cook's Proposition 1(c). Unfolded: every language $K$ in NP reduces to SS1 by a polynomial-time many-one reduction (Cook's Definition 3), composing the reduction with the algorithm decides $K$ in polynomial time (Proposition 1(a)), so NP $\subseteq$ P, and P $\subseteq$ NP (Cook §1, p. 2). The first direction uses membership, the second hardness. For the unrestricted question: SS1 is a special case (sort the weights, compute the quota, ask about player $n$), so a polynomial-time algorithm for the unrestricted question would decide SS1; and the unrestricted question is in NP by Proposition 14.5.
9. $O(nq)$ is polynomial in the *value* $q$, which can be $2^{\text{(number of bits)}}$; polynomial time is measured in the input's length. Proposition 14.6 is consistent with NP-completeness and settles nothing about P versus NP.

## Checked in Lean

- Theorem 14.3 and Theorem 14.4 on two vertices: [WeightedGraphGameTests.lean](../../../MathlibExtTest/GameTheory/WeightedGraphGameTests.lean) checks that a negative edge gives an empty core and Shapley payoffs $-1$ each, and that a positive edge of weight $6$ gives half-degrees $3$ in the core.
- The certificate of Proposition 14.5 on small games: [WeightedVoting.lean](../../../MathlibExtTest/GameTheory/WeightedVoting.lean) checks a swing witnessing positive power with no order named, and the absence of any swing for a weightless player.
- The decision problem itself is the **ATLAS wanted** statement above; it has no proof in ATLAS.
- Facts 14.1–14.2, Propositions 14.5–14.6 (their running times), Proposition 14.8 and Exercises 1–5 and 9 have written proofs only.

## Boundary mistakes

- **Complexity of "the Shapley value" without a representation.** Table, oracle, vote and graph inputs give different answers.
- **Pseudo-polynomial called polynomial.** $O(nq)$ is exponential in the bit length of $q$.
- **Enumeration called an algorithm bound.** Listing $n!$ orders is correct and exponential.
- **Merging labels.** MM's NP-completeness is cited literature; the ATLAS statement of NP-completeness is wanted, not proved; "in P iff P = NP" is a proved consequence; P vs NP is open as of the stated date. A course or library page that writes "positive power is not in P" asserts an open problem.
- **Promoting the graph case.** Half-degrees make the Shapley value easy for graph games; they say nothing about voting games, and DP show the core question for graph games is still NP-complete.
- **Approximation claims.** AGT's footnote 4 mentions sampling for submodular costs; the course proves no approximation guarantee and states none.
