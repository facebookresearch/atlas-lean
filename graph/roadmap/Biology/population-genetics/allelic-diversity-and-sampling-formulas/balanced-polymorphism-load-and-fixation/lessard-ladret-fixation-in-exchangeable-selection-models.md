# Lessard–Ladret fixation probability in exchangeable selection models

In exchangeable reproduction models with weak frequency-dependent selection, the sign of the first-order effect of selection on the fixation probability of a single mutant is given, for large populations in the Kingman domain, by the one-third law.

Let a population of size $N$ reproduce by an exchangeable Cannings model with selection in the sense of Lessard and Ladret: given type frequencies, individuals have fitnesses $1 + \delta\pi$, where $\pi$ is the expected payoff against a random other individual in a game with payoffs $a, b, c, d$ ($A$ against $A$, $A$ against $B$, $B$ against $A$, $B$ against $B$), and the expected offspring number of an individual is $N$ times its fitness divided by total fitness, up to $O(\delta^2)$, with neutral ($\delta = 0$) genealogy in the domain of attraction of Kingman's coalescent. Write $u_A(\delta, N) = 1/N + \delta\,u_1(N) + O(\delta^2)$.

**Theorem (Lessard and Ladret, 2007).** Under the hypotheses above, if $(a - c)/3 + 2(b - d)/3 \ne 0$, then for all sufficiently large $N$

$$
\operatorname{sign}\big(u_1(N)\big) = \operatorname{sign}\Big(\frac{a - c}{3} + \frac{2(b - d)}{3}\Big),
$$

so for each such $N$ and all sufficiently small $\delta > 0$ the mutant fixes with probability greater than $1/N$ if and only if $(a-c)/3 + 2(b-d)/3 > 0$; the limits are taken with $\delta \to 0$ first and then $N \to \infty$. When the right side is zero the sign of $u_1(N)$ is decided by finite-$N$ corrections to the first-order coefficient, or, if $u_1(N) = 0$, by higher powers of $\delta$. In the domain of a Lambda-coalescent the weights $1/3$ and $2/3$ change.

## Depends on

- [The one-third rule for weak selection in the Moran process](../../moran-model/one-third-rule-under-weak-selection.md)

## Proof depends on

- [The one-third rule for weak selection in the Moran process](../../moran-model/one-third-rule-under-weak-selection.md)
- [Fixation probability of the Moran process](../../moran-model/moran-fixation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Exchangeable selection model with fitness-proportional expected offspring numbers.
2. First-order expansion of the fixation probability via neutral genealogical quantities.
3. Kingman-domain limit giving the one-third weights and the zero case.

## Sources

- [S. Lessard and V. Ladret, *The probability of fixation of a single mutant in an exchangeable selection model*, J. Math. Biol. 54 (2007), 721–744](https://doi.org/10.1007/s00285-007-0069-7)
