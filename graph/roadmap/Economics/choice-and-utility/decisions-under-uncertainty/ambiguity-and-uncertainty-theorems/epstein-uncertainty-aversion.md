# Epstein definition and characterization of uncertainty aversion

Uncertainty aversion is defined by comparison with probabilistically sophisticated benchmarks; for Choquet expected utility it is characterized through a dominating probability that agrees with the capacity on unambiguous events, and it differs from convexity of the capacity.

**Setting.** Let $S$ be a state space with algebra $\Sigma$, $\mathcal{A}\subseteq\Sigma$ a given class of unambiguous events closed under complements and disjoint unions, $X$ outcomes and $\mathcal{F}$ the simple acts; unambiguous acts are $\mathcal{A}$-measurable. A preference $\succsim$ is uncertainty averse if there is a probabilistically sophisticated $\succsim^{ps}$ such that for every unambiguous act $h$ and every act $f$, $h\succsim^{ps}f$ implies $h\succsim f$ and $h\succ^{ps}f$ implies $h\succ f$.

**Theorem (Epstein 1999).** Let $\succsim$ be Choquet expected utility with utility $u$ and capacity $\nu$ satisfying the smoothness hypothesis of the paper. Then $\succsim$ is uncertainty averse if and only if there is a convex-ranged probability $m$ on $\Sigma$ with

$$
\nu(A)\le m(A)\ \text{ for all }A\in\Sigma,\qquad\nu(A)=m(A)\ \text{ for all }A\in\mathcal{A}.
$$

Convexity of $\nu$ is neither necessary nor sufficient for uncertainty aversion in this sense.

## Expansion

- Show the benchmark can be taken to rank acts by a probability $m$ agreeing with the decision maker on unambiguous acts.
- Compare bets: uncertainty aversion forces $\nu(A)\le m(A)$, and the converse follows from Choquet evaluation of acts.
- Construct capacities that are convex but fail the condition, and nonconvex ones that satisfy it.

## Depends on

- [Probabilistic sophistication](probabilistic-sophistication.md)
- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Proof depends on

- [Probabilistic sophistication](probabilistic-sophistication.md)

## Sources

- [Epstein (1999), A Definition of Uncertainty Aversion, Review of Economic Studies 66](https://doi.org/10.1111/1467-937x.00099)
