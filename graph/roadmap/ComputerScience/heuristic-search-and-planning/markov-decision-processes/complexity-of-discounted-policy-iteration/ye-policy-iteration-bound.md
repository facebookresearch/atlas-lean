# Ye's common bound for Howard's policy iteration and Simplex-PI

Consider a discounted Markov decision process with $n\ge 1$ states, nonempty finite action
sets $A_i$, $m=\sum_i |A_i|$ state-action pairs, stochastic transitions, real transition
rewards and discount $0<\gamma<1$. Start from any deterministic stationary policy.
At each update evaluate the current policy $\pi$ exactly. The gain at state $i$ is
$\max_{a\in A_i}Q^\pi(i,a)-V^\pi(i)$, using the action values for the current
policy value $V^\pi$. Stop without counting another update if no gain is positive.
Howard's rule selects all states with positive gain simultaneously. Simplex-PI selects
just one state of largest positive gain, breaking ties arbitrarily. In each selected
state choose any maximizing action from $A_i$. Keep the current action everywhere
else, including at all zero-gain ties.

For either choice the number of policy updates before reaching the optimal value in every
state is at most

$$
(m-n)\left\lceil\frac{n}{1-\gamma}\log\left(\frac{n^2}{1-\gamma}\right)\right\rceil,
$$

where $\log$ denotes the natural logarithm.

Results stated with one action set at every state apply through the reduction on [Switching rules for discounted policy iteration](discounted-policy-switches.md).

## Depends on

- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../../value-iteration/mdp.md)
- [Stochastic Markov decision process](../../value-iteration/stochastic.md)
- [Q-value of an action](../../value-iteration/q-value.md)
- [Value of a policy](../../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../value-iteration/optimal-value.md)

## Proof depends on

- [LP formulation and occupancy-measure duality](../lp-formulation-and-occupancy-measure-duality.md): unit initial weights and total mass $n/(1-\gamma)$.
- [Policy bases of the discounted occupancy program](discounted-policy-bases.md): one basic action per state, with basic mass at least one.
- [Simplex dictionaries and pivoting](../../../algebraic-and-numerical-algorithms/simplex-dictionaries-and-pivot-rules/simplex-dictionaries.md): one pivot for Simplex-PI, not for a simultaneous switch at several states.
- [Reduced costs and value differences for policy bases](policy-basis-gains.md): for either rule, progress by at least the largest gain and permanent elimination of a nonoptimal action in each block of $\lceil n\log(n^2/(1-\gamma))/(1-\gamma)\rceil$ updates from a nonoptimal policy.
- [One step of Simplex-PI contracts the sum of value errors](simplex-pi-value-error.md)
- [One step of Howard's policy iteration contracts the value error](howard-value-error.md)

## Sources

- B. Scherrer, [*Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*](https://arxiv.org/pdf/1306.0386v4), arXiv:1306.0386v4 (2016), §1, pp. 1–3 and footnote 2 for the two rules, §2, p. 3, Theorem 1 with the paragraphs before and after it, for the ceiling bound and the linear-programming proof, credited there to Ye. Lemmas 2 and 3 distinguish the two progress estimates. The arXiv listing names Mathematics of Operations Research (INFORMS, 2016) as the paper's venue (arXiv:1306.0386v4, listing read 20 December 2026).
- I. Post and Y. Ye, [*The simplex method is strongly polynomial for deterministic Markov decision processes*](https://arxiv.org/pdf/1208.5083v2), arXiv:1208.5083v2 (2013), §2, pp. 3–5, Lemmas 2.3 and 2.5 and Definition 2.4 for the basis, pivot and gain correspondences, also for stochastic transitions; §3, p. 6, for Ye's argument for stochastic transitions: the gap bound $n\Delta/(1-\gamma)$, progress of at least $\Delta$ per pivot and permanent elimination of an action once the gap has shrunk by the factor $n^2/(1-\gamma)$. The arXiv listing states the paper appeared in SODA 2013 (arXiv:1208.5083v2, listing read 20 December 2026).
- J. Huang, [*Recent Progress on the Complexity of Solving Markov Decision Processes*](https://people.orie.cornell.edu/jh2543/prelimWriteup.pdf), Cornell ORIE survey, §1.3.5, p. 9, and §2.3.1, (15)–(18), pp. 14–15, for the LP account of progress and permanent action elimination under both rules.
- Y. Ye, [*The Simplex and Policy-Iteration Methods Are Strongly Polynomial for the Markov Decision Problem with a Fixed Discount Rate*](https://web.stanford.edu/~yyye/SimplexMDP4.pdf), author's second revision, §§3.1–3.2 and §4, Theorem 4.2 and Corollary 4.1 (not read; unverified).
