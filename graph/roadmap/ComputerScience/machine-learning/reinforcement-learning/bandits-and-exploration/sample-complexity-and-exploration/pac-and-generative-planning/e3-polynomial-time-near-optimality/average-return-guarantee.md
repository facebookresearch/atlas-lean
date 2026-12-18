# E3 guarantee for the average return

This node is still to be broken down. It covers a guarantee for the average-return (undiscounted) criterion of the E3 algorithm, or of an algorithm built on it: one algorithm and one polynomial, the same for every MDP of the class considered, such that from a given start state the number of actions and the computation time are polynomial in $N$, $1/\varepsilon$, $1/\delta$ and a mixing time $T$, and, outside an event of probability at most $\delta$, the realized average of all payoffs received over the run comes within $\varepsilon$ of the best asymptotic average return of a class of policies that mix within $T$.

The source's original scope is the undiscounted part of Kearns and Singh's Theorem 3: unichain MDPs with $N$ states and $k$ actions whose payoff distributions have means in $[0, R_{\max}]$ and variances at most a fixed $\mathrm{Var}_{\max}$; an algorithm whose inputs are $\mathrm{opt}(\Pi^{T,\varepsilon}_M)$, $\varepsilon$, $\delta$, $N$ and $T$, where $\mathrm{opt}(\Pi^{T,\varepsilon}_M)$ is the best asymptotic average return of an ergodic policy with [$\varepsilon$-return mixing time](../epsilon-return-mixing-time.md) $\le T$; and the conclusion that the realized average of the whole run exceeds $\mathrm{opt}(\Pi^{T,\varepsilon}_M) - \varepsilon$ outside an event of probability at most $\delta$, within polynomially many actions and polynomial computation time in $1/\varepsilon$, $1/\delta$, $N$, $T$ and $R_{\max}$. The source's proof does not establish this statement: it runs E3 with $T$ taken as the $\varepsilon/2$-return mixing time (Section 5.5, p. 226) and bridges to $\Pi^{T,\varepsilon}_M$ by note 1 (p. 231), a relation between the two mixing times that the source states without proof; no cited source settles the statement for the class $\Pi^{T,\varepsilon}_M$. The proof also takes sample counts logarithmic in $1/\delta$ from Chernoff bounds, for the payoff estimates (Lemma 5, p. 221) and for the realized return of the exploitation blocks (p. 228); it does not establish such exponential concentration for payoffs whose variance alone is bounded, and no cited source settles the claim in that setting.

## Expansion

A good expansion states a corrected guarantee of the kind described above and lists its prerequisites. It has to settle, from a settled source or a Lean proof: the class of competing policies, including the mixing parameter that defines it relative to the accuracy $\varepsilon$; the inputs the algorithm receives; the payoff assumptions (bounded payoffs, or only bounded variances, with the dependence on $\delta$ each allows); whether the polynomial is uniform in $R_{\max}$; and the algorithm's internal thresholds, in particular the exploitation test, as they enter the proof. This node is the open task of finding such a guarantee. It does not assert the source's statement for the class $\Pi^{T,\varepsilon}_M$ and is not a conjecture that this statement holds.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Epsilon-return mixing time](../epsilon-return-mixing-time.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Independence of σ-fields, random variables and events](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Explicit Explore or Exploit algorithm](../explicit-explore-or-exploit-algorithm.md)
- [Known-state MDP](../known-state-mdp.md)
- [Simulation lemma for T-step returns with payoff errors](simulation-lemma-with-payoff-errors.md)
- [Returns in the known-state MDP are at most the true returns](../../induced-on-return-le.md)
- [Explore or Exploit Lemma](../explore-or-exploit-lemma.md)
- [The dynamic programming policy attains the value iterate](../../../../../../heuristic-search-and-planning/optimality-of-stationary-policies/n-stage-value-dp-policy.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, doi:10.1023/A:1017984413808: Definitions 1–6 (Sections 2 and 3, pp. 211–215), Theorem 3 (Main Theorem, Section 5, pp. 216–217) and its proof (Sections 5.1–5.5, pp. 217–228, with equations (45), (48) and (49)), Section 6 (pp. 228–230) on removing the inputs, Section 7 (p. 230) on multichain MDPs and note 1 (p. 231).
