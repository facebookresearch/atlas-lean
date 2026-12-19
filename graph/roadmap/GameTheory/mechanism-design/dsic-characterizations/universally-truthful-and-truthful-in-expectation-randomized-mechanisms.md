# Universally truthful randomized mechanisms

Let $I$ be a set of agents, agent $i$ having a set $\Theta_i$ of types, let $O$ be a set of outcomes, and let $u_i(\theta_i, o) \in \mathbb{R}$ be private-value utilities. A *randomized mechanism* is a discrete probability distribution over deterministic direct mechanisms $f : \prod_i \Theta_i \to O$, one distribution being used for every profile of reports. It is *universally truthful* if every deterministic mechanism $f$ in its support, that is, drawn with positive probability, is [dominant-strategy incentive compatible](../revelation-principle/is-dominant-strategy-incentive-compatibl.md) for the utilities $u$.

## Remarks

The source's claims beyond the statement above. Nisan also defines the weaker notion: "A randomized mechanism is incentive compatible in expectation if truth is a dominant strategy in the game induced by expectation. That is, if for all $i$, all $v_i$, $v_{-i}$, and $v_i'$, we have that $E[v_i(a) - p_i] \ge E[v_i(a') - p_i']$, where $(a, p_i)$, and $(a', p_i')$ are random variables denoting the outcome and payment when $i$ bids, respectively, $v_i$ and $v_i'$, and $E[\cdot]$ denotes expectation over the randomization of the mechanism." (Section 9.5.6, Definition 9.38, p. 232).

## Sources

- N. Nisan, "Introduction to mechanism design (for computer scientists)", in *Algorithmic Game Theory*, N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Cambridge University Press, 2007, Chapter 9: Section 9.5.6, Definition 9.38, pp. 231–232 (randomized mechanisms as distributions over deterministic mechanisms, and incentive compatibility in the universal sense and in expectation).
