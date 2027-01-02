# Screening with moral hazard under limited liability

A screening model has a set $\Theta$ of types, a topological space $E$ of efforts,
and $N$ output values, where $N$ is a natural number. The real outputs $x_i$
are strictly increasing in $i=1,\ldots,N$. For each type $\theta$ and effort $e$,
let $p^\theta_{e,i}$ be the probability of $x_i$ and $c^\theta_e$ the real cost
of that effort. The probabilities are nonnegative and sum to $1$ over $i$.
For each type, $e\mapsto c^\theta_e$ and each $e\mapsto p^\theta_{e,i}$ are
continuous, and some effort $e$ has $c^\theta_e\le 0$. The conditions over types
or type–effort pairs are vacuous when there are none; a sum over no outputs
is zero.

## Idea

A contract gives a payment for each possible output. A mechanism has to make
each type willing to take its assigned contract and effort rather than take
another type's contract or change its effort. The two effort-switch identities
compare efforts with the contract held fixed.

## Statements

- [The screening model](screening-model.md)
- [The agent's payoff](agent-payoff.md)
- [The principal's payoff](principal-payoff.md)
- [Mechanisms with limited liability](mechanisms-with-limited-liability.md)
- [Mechanisms that offer a single contract](single-contract-mechanisms.md)
- [Bounded mechanisms](bounded-mechanisms.md)
- [Multiplicative separability](multiplicative-separability.md)
- [Participation under limited liability](participation-under-limited-liability.md)
- [The agent's payoff change from switching efforts](agent-payoff-effort-switch.md)
- [The principal's payoff change from switching efforts](principal-payoff-effort-switch.md)

## Remarks

The source's claims beyond the statement above. The motivating setting takes
the principal and agent to be risk-neutral, the set of types to be nonempty,
and the effort space to be nonempty and compact metric, with
$\min_{e\in E}c^\theta_e\le 0$ for each type $\theta$. Assumption 1 also takes
$\Theta$ to be measurable, the probabilities and costs to be jointly
continuous in $(e,\theta)$, and the probabilities to be bounded away from zero.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Section 2 (model, (IC), (IR), (LL)), Definition 1 (multiplicative separability) and equations (4)–(7). The source's Assumption 1 also makes $\Theta$ measurable, the maps jointly continuous in $(e, \theta)$ and the probabilities bounded away from zero; pages that need these assume them explicitly. Read in the published version (open access, CC BY-NC 4.0).
