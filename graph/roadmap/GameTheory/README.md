# Game Theory

Game theory studies strategic and combinatorial interaction, equilibria, winning conditions, and optimal play. For a first course, start with [Game Theory: Strategy, Information, and Incentives](#game-theory-strategy-information-and-incentives).

## Study mathematical methods for economics and computation

- **[A fifteen-week course: certify an allocation, then find an equilibrium](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/econcs-methods/README.md).** Start with the [greedy algorithm on a matroid](../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/README.md), certify an optimal production plan with [strong duality](../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md) and an [exact rational gap checker](../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/rational-lp-gap-checker/README.md), see where fractional matchings beat integral ones through [Edmonds' matching polytope theorem](../GraphTheory/matchings-and-flows/matching-polytope/matching-polytope-eq.md), and finish with [Nash's theorem](noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md) and [competitive equilibrium in an exchange economy](../Economics/general-equilibrium/existence-of-competitive-equilibrium/README.md).

## Explore game theory

The largest part of the subject is [combinatorial games](combinatorial-games/README.md), most of them impartial. The
[Sprague–Grundy theorem](combinatorial-games/impartial-games/sprague-grundy-theorem/README.md) makes every impartial game equivalent to
a Nim heap, and the field works out P-positions and Grundy values game by game, from
[Wythoff's game](combinatorial-games/impartial-games/wythoff-s-game/README.md), whose P-positions are the pairs
$(\lfloor n\varphi \rfloor, \lfloor n\varphi \rfloor + n)$ and their reflections, to variants of Nim, chocolate bar
games and [Sylver Coinage](combinatorial-games/impartial-games/sylver-coinage/README.md), where opening with a prime greater than $3$
wins. The partizan game [Snort](combinatorial-games/partizan-games/snort/README.md) is a second-player win on opposable graphs.
[Social choice](social-choice/README.md) has the theorems of Arrow and of Gibbard and Satterthwaite; with money and quasi-linear utilities, [mechanism design](mechanism-design/README.md) has the revelation principle, Myerson's characterization of incentive-compatible auctions with revenue equivalence and the optimal posted price, Vickrey–Clarke–Groves mechanisms and the Myerson–Satterthwaite impossibility of efficient bilateral trade.
[Cooperative games](cooperative-games/README.md) have the
[Bondareva–Shapley theorem](cooperative-games/bondareva-shapley-theorem/README.md): a game with transferable utility
has a nonempty core exactly when it is balanced.
[Noncooperative games](noncooperative-games/README.md) cover the minimax theorem, Nash's theorem (proved from Brouwer's fixed-point theorem),
potential and congestion games, and the algorithmic theory of the price of anarchy: Wardrop equilibria of
routing games, the bounds $4/3$ and $5/2$ for affine costs, the $H(k)$ price of stability of fair cost
sharing, Braess's paradox and no-regret dynamics.

- [Combinatorial game theory](combinatorial-games/README.md)
- [Cooperative game theory](cooperative-games/README.md)
- [Mechanism design](mechanism-design/README.md)
- [Noncooperative games](noncooperative-games/README.md)
- [Matching markets](matching-markets/README.md)
- [Social choice theory](social-choice/README.md)
- [Aggregative games](aggregative-games/README.md)
- [Unsorted yet](not-yet-classified/README.md)

## Game Theory: Strategy, Information, and Incentives

Two groups want to meet, but prefer different venues. Does it matter whether they choose independently, one goes first, or a coin tells both where to go? Keep that question in mind throughout this fourteen-week undergraduate course. By the end, you should be able to **choose a solution concept, calculate its predictions, and name the assumption that makes the calculation valid**.

Bring elementary probability (including conditioning on an event of positive probability), algebra and inequalities. No fixed-point theory, linear programming or previous game theory is assumed. The strategic and informational sequence follows [Yale ECON 159](https://oyc.yale.edu/economics/econ-159) and [MIT 14.12](https://ocw.mit.edu/courses/14-12-economic-applications-of-game-theory-fall-2025/lists/lecture-notes/), especially MIT chapters 3–7, 9, 11–12 and 14–15. Section numbers below refer to Osborne and Rubinstein, [*A Course in Game Theory*](https://www.economics.utoronto.ca/osborne/cgt/TOC.HTM) (1994). The links in the left column lead to worked problems. Attempt each before reading its solution.

| Weeks and unit | Sequence | What to hand in |
| --- | --- | --- |
| 1–4: [Simultaneous choice](noncooperative-games/support-enumeration/README.md#simultaneous-choice-check-every-deviation) | 1. Players, actions, payoffs. 2. Dominance and best replies. 3. Mixed actions, supports and unused-action checks. 4. Zero-sum LP duality versus a fixed point in a general game. §§2.1–2.5, 3.1, 4.2–4.3. | Mark a payoff table, solve matching pennies, then diagnose a support calculation that gives the wrong answer. Explain why the existence proof is not an algorithm. |
| 5–8: [Timing and information](noncooperative-games/extensive-form-repeated-and-bayesian-games/README.md#timing-and-information-what-can-the-player-observe) | 5. Strategies on trees and backward induction. 6. Merge two nodes into one information set. 7. Types, conditioning and a first-price auction. 8. Finite versus infinite repetition. §§6.1–6.2, 6.4, 11.1, 2.6, 8.2–8.5, 8.10. | Submit two full contingent plans, a best-response calculation for each bidder type, and a discount threshold with its punishment check. |
| 9–10: [Coordination and learning](noncooperative-games/correlated-equilibria/README.md#coordination-and-learning-when-is-the-deviation-chosen) | 9. Private recommendations and conditional obedience. 10. External regret and the empirical joint distribution. §3.3; Roughgarden, *No-Regret Dynamics*, §3. | Derive the Chicken inequalities. Give a history with zero average regret in the limit whose empirical law fails a conditional obedience test. |
| 11–12: [Coalitions and institutions](cooperative-games/README.md#coalitions-and-institutions-who-may-deviate) | 11. Blocking, the core and marginal contributions. 12. Bidder incentives under first- and second-price rules. §§13.1–13.2, 14.4; Vickrey (1961). | Compute the entire glove-game core and its Shapley value. Prove the second-price bid comparison for every rival bid, including a tie. |
| 13–14: [Capstone](#capstone-one-payoff-table-three-institutions) and [research questions](#two-open-questions) | 13. Reuse the same payoffs under three institutions. 14. Defend the model against joint observations; distinguish an existence theorem, a complexity classification and an open conjecture. | Give all equilibria or obedience inequalities, an off-path action, and one observation that separates the models. State exactly what each cited research result leaves unresolved. |

### Capstone: one payoff table, three institutions

Row and column choose venues A or B. Each cell gives (row payoff, column payoff). **Before calculating**, write down what a player knows at the instant it can deviate in each institution.

| Row / column | A | B |
| --- | --- | --- |
| A | $(2,1)$ | $(0,0)$ |
| B | $(0,0)$ | $(1,2)$ |

**1. Simultaneous choice.** Each player best responds by matching a pure opponent, so $(A,A)$ and $(B,B)$ are strict Nash equilibria; neither mismatch is one. If either player is pure, the other's unique best reply is pure as well. This rules out the half-mixed boundary cases. For an interior equilibrium put $p=\Pr(\text{row A})$ and $q=\Pr(\text{column A})$. Row earns $2q$ from A or $1-q$ from B, so row mixes only if $q=1/3$. Column earns $p$ from A or $2(1-p)$ from B, so column mixes only if $p=2/3$. At these probabilities all actions are best replies: there are no unused ones. Independently drawn actions put probability $2/9$ on each diagonal cell and $5/9$ on mismatches. Each player's payoff is $2/3$. These are all three equilibria; the pure-equilibrium payoffs differ.

**2. Observable commitment.** Row chooses a venue, not a mixed distribution; column sees the realized choice. Column's entire strategy is **A after A, B after B**: following A gives $1>0$, following B gives $2>0$. Knowing this, row chooses A for $2$ rather than B for $1$. The subgame-perfect outcome is $(A,A)$, paying $(2,1)$. “Column chooses A” describes the path but misses its action after B. That off-path response is exactly what row must know to compare its two options.

**3. A public coin.** Heads recommends A to both; tails recommends B to both. If the other follows, after heads the two players receive $(2,1)$ by obeying and either switch gives its switcher zero; after tails the corresponding comparison is $(1,2)$ versus zero. Both recommendations have positive probability, so those four comparisons check obedience. The fair joint law pays each player $(2+1)/2=3/2$. In this example making the signal public reveals no more than the identical recommendation already does. This is a lottery over two pure Nash profiles, unlike the Chicken example.

With **two independent fair coins**, suppose each group follows its own flip. Each cell now has probability $1/4$, so each player gets $(2+1)/4=3/4$. This is a payoff calculation for compliance, **not** another equilibrium: against a fair column, row prefers A ($1$ rather than $1/2$); against a fair row, column prefers B by the same margin. Both coin models predict each group's fraction of A choices is $1/2$. What data should an observer keep? Pair the venues from the **same meeting**: the mismatch probability is $0$ with the common coin and $1/2$ with independent coins. Equivalently, the chance that column chose A conditional on row choosing A is $1$ versus $1/2$. Separate frequency totals lose the evidence. A single mismatch rules out perfect compliance with the common coin; a finite record with no mismatches does not by itself prove that a common coin was used.

### Following the mathematical results

Read the linked [finite mixed-equilibrium theorem](noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md), [backward induction result](noncooperative-games/extensive-form-repeated-and-bayesian-games/backward-induction-and-subgame-perfection/exists-is-backward-induction-is-subgame.md), [conditional-utility identity](noncooperative-games/extensive-form-repeated-and-bayesian-games/cond-interim-mul-marginal-eq-sum.md) and [Chicken certificate](noncooperative-games/correlated-equilibria/chicken-ce-separates-mixed-nash.md) with the examples. These and the [matching-pennies proof](https://github.com/facebookresearch/atlas-lean/blob/22e7d0c58eb042f1952e588a309a1cb1a68fd254/MathlibExt/GameTheory/MatchingPennies.lean) are results of Atlas's **MathlibExt**. Upstream **Mathlib**, at the course revision's dependency pin, supplies the [simplex of nonnegative weights summing to one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean) and [probability mass functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ProbabilityMassFunction/Basic.lean), not those game-theoretic conclusions. The [Atlas statement of bimatrix PPAD membership](noncooperative-games/bimatrix-games-and-the-lemke-howson-algorithm/bimatrix-polyhedral-theory/two-player-nash-equilibrium-is-in-ppad.md) gives the reduction in prose; consult the primary paper below for completeness. The venue calculations are worked exercises, not additional Lean theorems. A missing formal proof would not make an established result open.

### Two open questions

**1. Exact equilibrium search (status checked December 4, 2026).** Given two explicitly listed rational payoff matrices of arbitrary finite dimensions $m,n\ge1$, is there a deterministic algorithm that outputs *some exact* mixed Nash equilibrium in time polynomial in the **total binary input length**, including payoff numerators and denominators? Rational bimatrix games have a rational equilibrium with polynomial-size encoding; the question is how to *find* one, not how to verify it. Chen, Deng and Teng, [*Settling the Complexity of Computing Two-Player Nash Equilibria*, Theorem 1.1](https://arxiv.org/pdf/0704.1678), prove this total search problem is **PPAD-complete**: it reduces to finding another endpoint in an implicitly represented directed path system, and every PPAD problem reduces to it in polynomial time. A polynomial-time algorithm would put all of PPAD in deterministic polynomial-time search, and conversely. No separation is proved: completeness is not an unconditional superpolynomial lower bound. Zero-sum LPs are a special case. A recent [continuous-update construction](https://arxiv.org/abs/2612.00811v1) distinguishes efficient *individual updates* and convergence in the limit from a polynomial bound on obtaining an exact answer. Neither approximate play nor a fixed point's existence settles the question.

**2. Complete EFX for additive goods (status checked December 4, 2026).** For every finite nonempty set of agents of unrestricted size, every finite set $G$ of indivisible goods, and values $v_i(g)>0$ for each agent and good, let $v_i(S)=\sum_{g\in S}v_i(g)$. Is there always a partition $(X_i)_i$ of **all** goods, allowing empty bundles, such that for every ordered pair $i\ne j$ and **every** $g\in X_j$,

$$
v_i(X_i)\ge v_i(X_j\setminus\{g\})?
$$

The comparison uses the *envier's* values on both sides; an empty envied bundle imposes no test. EF1 needs only **one** suitable removal from a nonempty envied bundle, not every removal: [Caragiannis et al., Theorem 3.2](https://www.cse.iitb.ac.in/~swaprava/courses/cs6002/papers/caragiannis-etal-nash-ec16.pdf) gives complete EF1 via maximum Nash welfare. For example, from one agent's viewpoint its own bundle is worth $2$ and the other's two items are worth $3$ and $1$: removing the $3$ cures envy but removing the $1$ does not. Approximate $\alpha$-EFX instead multiplies the right side by $\alpha<1$ (positive factor): a [November 2026 preprint](https://arxiv.org/abs/2611.41829v1) reports a complete guarantee of about $0.6478$ for additive values, not $1$. Leaving a good unallocated is another relaxation, not completeness.

Exact positive results include [three additive agents](https://arxiv.org/abs/2002.05119) and [at most $n+3$ goods for $n$ agents](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2021.66); a [2026 preprint](https://arxiv.org/abs/2608.08590) reports four additive agents and up to nine goods. None covers unboundedly many agents **and** goods. The [2026 counterexamples for submodular valuations](https://arxiv.org/abs/2604.18216v4) use valuations outside the additive class; a failure in that larger class is not a counterexample here. Whether complete **exact** EFX always exists under the stated strictly positive additive assumptions remains open.
