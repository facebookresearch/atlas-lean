# Characterization of single-crossing random utility by monotonicity and centrality

Let $(X, \succ)$ be a finite strictly linearly ordered set and $\rho$ a [stochastic choice function](single-crossing-random-utility-model.md) on all nonempty menus of $X$. Then $\rho$ is a SCRUM stochastic choice function if and only if it satisfies:

- *Monotonicity*: for all nonempty menus $B \subseteq A$ and all $x \in B$, $\rho(x, A) \le \rho(x, B)$;
- *Centrality*: for all $x \succ y \succ z$ with $\rho(y, \{x, y, z\}) > 0$, $\rho(x, \{x, y\}) = \rho(x, \{x, y, z\})$ and $\rho(z, \{y, z\}) = \rho(z, \{x, y, z\})$.

The source's proof constructs the representing SCRUM from the binary choice probabilities.

## Depends on

- [Single-crossing random utility model](single-crossing-random-utility-model.md)

## Proof depends on

- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)

## Sources

- J. Apesteguia, M. A. Ballester and J. Lu, "Single-crossing random utility models", *Econometrica* 85(2) (2017), 661–674, <https://doi.org/10.3982/ECTA14230>, Section 3, the properties MON and CEN and Theorem 1. The page states MON for $x \in B \subseteq A$, matching the source's gloss that the probability of selecting an option does not increase when alternatives are added.
