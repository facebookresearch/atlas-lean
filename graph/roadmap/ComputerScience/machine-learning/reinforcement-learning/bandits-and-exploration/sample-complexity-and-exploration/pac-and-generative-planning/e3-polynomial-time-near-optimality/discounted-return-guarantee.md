# E3 guarantee for the discounted return

In a discounted MDP with $N$ states and payoffs in $[0, R_{\max}]$, a learner told the optimal values $V^*_M(i)$ stops, outside an event of probability at most $\delta$ and after polynomially many actions, at a state $i$ and outputs a $T$-step policy whose expected discounted return over its $T$ steps from $i$ is at least $V^*_M(i) - \varepsilon$.

**Theorem.** Fix $k \ge 1$ actions and a payoff bound $R_{\max} > 0$. Consider Markov decision processes $M$ on states $1, \dots, N$ with actions $a_1, \dots, a_k$ and transition probabilities $P^a_M(ij)$, in which each state $i$ carries a payoff distribution on $[0, R_{\max}]$ whose mean is $R_M(i)$. A learner acts in $M$ from a given start state $i_1$. At each step $t$, in state $i_t$, it receives a payoff that, given the history so far, is a fresh draw from the payoff distribution of $i_t$; it then either stops or chooses an action $a_t$ as a function of that history and of its own independent randomness; and, given the resulting history and $a_t$, the next state $i_{t+1}$ is a fresh draw from $P^{a_t}_M(i_t\, \cdot)$.

For a discount factor $0 \le \gamma < 1$, write $V^*_M(i)$ for the [optimal value](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md) of $M$ at state $i$, with reward $R_M(i)$ for every action taken at $i$. For $T \ge 1$, a $T$-step policy $\pi = (\pi_1, \dots, \pi_T)$ is a sequence of maps from states to actions, and its discounted return over $T$ steps, started at $i$, is

$$V^\pi_M(i, T) = \sum_p \Pr^\pi_M[p] \sum_{t=1}^{T} \gamma^{t-1} R_M(i_t), \qquad \Pr^\pi_M[p] = \prod_{t=1}^{T} P^{\pi_t(i_t)}_M(i_t i_{t+1}),$$

summing over the sequences $p = (i_1, \dots, i_{T+1})$ of states with $i_1 = i$.

There are a learning algorithm $A$, which takes as inputs $\varepsilon > 0$, $0 < \delta < 1$, $N$, the discount factor $\gamma$ and a real number $v_i$ for every state $i$, and a polynomial $p$, depending only on $k$ and $R_{\max}$, such that the following holds for every such $M$, every start state and all $\varepsilon > 0$, $0 < \delta < 1$ and $0 \le \gamma < 1$. Run on $M$ with $v_i = V^*_M(i)$ for every $i$, outside an event of probability at most $\delta$ the algorithm $A$ stops after at most $p(1/\varepsilon, 1/\delta, N, 1/(1-\gamma))$ actions and computation time at most $p(1/\varepsilon, 1/\delta, N, 1/(1-\gamma))$, at a state $i$, and outputs an integer $T \ge 1$ and a $T$-step policy $\hat\pi$ with

$$V^{\hat\pi}_M(i, T) \ge V^*_M(i) - \varepsilon.$$

No unichain assumption is made. The guarantee concerns the state where $A$ stops, not the start state, and compares the discounted return of the output policy over its $T$ steps with the infinite-horizon optimal value.

## Remarks

The source's claims beyond the statement above. Theorem 3 (Main Theorem, p. 217) states this guarantee with a bound polynomial also in $R_{\max}$, for payoff distributions of any shape whose means lie in $[0, R_{\max}]$ and whose variances are at most a fixed $\mathrm{Var}_{\max}$ (Definition 1, p. 211). The source fixes $R_{\max}$ (Section 2, p. 211), and its proof does not establish a polynomial bound uniform in $R_{\max}$. Its proof takes sample counts logarithmic in $1/\delta$ from Chernoff bounds for the payoff estimates (Lemma 5, p. 221); the source's proof does not establish such exponential concentration for payoffs whose variance alone is bounded, and no cited source settles the claim in that setting. Theorem 3 phrases the conclusion as $V^{\hat\pi}_M(i) \ge V^*(i) - \varepsilon$ for the infinite-horizon discounted return of the output policy, without saying how that policy acts after its $T$ steps; E3 obtains the policy by running discounted value iteration for $T$ stages in its estimated known-state MDP (Sections 5.4 and 5.5, pp. 224–227). Section 5.4 names as exploration policy one that maximizes the chance of entering the absorbing state within $T$ steps (p. 224), and describes computing it by undiscounted value iteration in a copy of the estimated known-state MDP that pays $R_{\max}$ at the absorbing state and $0$ elsewhere (p. 225). The proof then cites Lemma 8 for the claim that each attempted exploration leaves the known states with probability at least $\varepsilon/(2G^T_{\max})$, with $T$ the horizon time (p. 226); that appeal does not carry Lemma 8's bound for a policy of the true known-state MDP over to the policy computed in the estimated model, and no cited source settles this bound. Its inputs are $V^*(i)$, $\varepsilon$, $\delta$ and $N$; it takes the horizon time to be $1/(1-\gamma)$, and notes that the horizon time follows from knowing $\gamma$ (Section 6, p. 228). The proof bounds the number of actions and the computation time by equations (46) and (47) (pp. 227–228). Section 6 (pp. 228–229) sketches how to dispense with the input $V^*$ by first testing the exploration policy; the source states this without a detailed proof. Section 7 (p. 230) adds that the discounted guarantee needs no change for multichain MDPs.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Independence of σ-fields, random variables and events](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [T-step discounted return of a policy in a Markov decision process](../../truncated-discounted-value.md)

## Proof depends on

- [Explicit Explore or Exploit algorithm](../explicit-explore-or-exploit-algorithm.md)
- [Known-state MDP](../known-state-mdp.md)
- [Simulation lemma for T-step returns with payoff errors](simulation-lemma-with-payoff-errors.md)
- [Returns in the known-state MDP are at most the true returns](../../induced-on-return-le.md)
- [Explore or Exploit Lemma](../explore-or-exploit-lemma.md)
- [Epsilon-horizon time truncation](../epsilon-horizon-time-truncation.md)
- [The dynamic programming policy attains the value iterate](../../../../../../heuristic-search-and-planning/optimality-of-stationary-policies/n-stage-value-dp-policy.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md)

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, doi:10.1023/A:1017984413808: Definitions 1–4 (Section 2, pp. 211–213), Lemma 2 (Section 4, pp. 215–216), Theorem 3 (Main Theorem, Section 5, pp. 216–217), its proof (Sections 5.1–5.5, pp. 217–228, with equations (45)–(47)) and Sections 6 and 7 (pp. 228–230).
