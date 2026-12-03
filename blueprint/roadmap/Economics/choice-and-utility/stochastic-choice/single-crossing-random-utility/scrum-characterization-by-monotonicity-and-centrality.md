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

- J. Apesteguia, M. A. Ballester and J. Lu, "Single-crossing random utility models", *Econometrica* 85(2) (2017), 661–674, <https://doi.org/10.3982/ECTA14230>, Section 3, the properties MON and CEN and Theorem 1. The page states MON for $x \in B \subseteq A$, matching the source's gloss that the probability of selecting an option does not increase when alternatives are added. The appendix proof of necessity (Claim 7) uses that every random utility stochastic choice function satisfies monotonicity, which follows from the model page directly: for $x \in B \subseteq A$, every order under which $x$ is the best element of $A$ also makes $x$ the best element of $B$, so $\rho_\mu(x, A) \le \rho_\mu(x, B)$. Sufficiency (Claims 1–6) defines, for each θ ∈ (0, 1], the strict linear order $P_\theta$ that puts $x$ above $y$ (for $y \succ x$) exactly when $\rho(x, \{x, y\}) \ge \theta$, gives each order the Lebesgue measure of the set of θ producing it, and shows from MON and CEN that this random utility model reproduces $\rho$ and is single-crossing; it uses Lebesgue (Borel) measure on (0, 1], specifically that a half-open interval $(a, b]$ with $a \le b$ has measure $b - a$ and finite additivity over disjoint intervals (each set $\{\theta : P_\theta = P\}$ is a finite union of intervals because only finitely many thresholds $\rho(x, \{x, y\})$ occur); no other outside result is used.
