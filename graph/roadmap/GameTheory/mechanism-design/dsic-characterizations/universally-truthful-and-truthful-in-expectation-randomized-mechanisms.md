# Universally truthful randomized mechanisms

Let $I$ be a set of agents, agent $i$ having a set $\Theta_i$ of types, let $O$ be a set of outcomes, and let $u_i(\theta_i, o) \in \mathbb{R}$ be private-value utilities. A *randomized mechanism* is a discrete probability distribution over deterministic direct mechanisms $f : \prod_i \Theta_i \to O$, one distribution being used for every profile of reports. It is *universally truthful* if every deterministic mechanism $f$ in its support, that is, drawn with positive probability, is [dominant-strategy incentive compatible](../revelation-principle/is-dominant-strategy-incentive-compatibl.md) for the utilities $u$.

## Remarks

The source's claims beyond the statement above. Truthfulness in expectation is weaker: when expected utilities are defined, no agent can increase their expected utility by misreporting, for any true type and any fixed reports of the other agents (Nisan, Section 9.5.6, Definition 9.38, p. 232) (not read; unverified).

## Sources

- N. Nisan, "Introduction to mechanism design (for computer scientists)", in *Algorithmic Game Theory*, N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Cambridge University Press, 2007, Chapter 9: Section 9.5.6, Definition 9.38, pp. 231–232 (randomized mechanisms as distributions over deterministic mechanisms, and incentive compatibility in the universal sense and in expectation).
