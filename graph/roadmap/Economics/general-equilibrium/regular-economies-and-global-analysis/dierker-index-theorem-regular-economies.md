# Dierker's Index Theorem for Regular Economies

The indices of the equilibria of a regular economy add up to one. Consequently a regular economy has an odd number of equilibria, and it has a unique equilibrium whenever every equilibrium has positive index.

## Statement

Let $f_1, \dots, f_m$ be smooth demand functions as in [smooth regular exchange economy](smooth-regular-exchange-economy.md) and let $\omega \in \Omega$ be a regular economy. Then

$$
\sum_{p \in E(\omega)} \operatorname{index}_\omega(p) = 1, \qquad \operatorname{index}_\omega(p) = \operatorname{sign} \det\bigl(-J_\omega(p)\bigr).
$$

In particular:

1. the number of equilibrium prices of $\omega$ is odd, so $E(\omega)$ is nonempty;
2. if $\det\bigl(-J_\omega(p)\bigr) > 0$ for every $p \in E(\omega)$, then $\omega$ has exactly one equilibrium price.

## Depends on

- [Smooth Regular Exchange Economy](smooth-regular-exchange-economy.md)
- [Debreu's Generic Finiteness Theorem for Regular Economies](debreu-regular-economies-finiteness.md)

## Proof depends on

- [Debreu's Generic Finiteness Theorem for Regular Economies](debreu-regular-economies-finiteness.md)
- [Existence of Zero Excess Demand via Brouwer](../existence-of-competitive-equilibrium/exists-excess-demand-eq-zero-of-brouwer.md)

## Expansion

1. *Finiteness.* By Debreu's theorem, a regular economy has finitely many equilibria, so the sum is finite.
2. *Vector field on the simplex.* The excess demand $Z_\omega$ restricted to $S$ is a tangent vector field to the simplex by Walras's law (after the standard projection). The boundary condition implies that near the relative boundary of $S$ the excess demand for the cheapest commodities is large and positive, so the field points into $S$.
3. *Degree computation.* Choose a compact sub-simplex $K$ containing all equilibria on whose boundary $Z_\omega$ points inward. Apply Poincaré–Hopf to the outward-pointing vector field $-Z_\omega$ on $K$ (equivalently, Brouwer degree theory, the same circle of ideas as the Brouwer-based existence proof): the sum of its indices at its zeros, which are the equilibria, equals the Euler characteristic of $K$, which is $1$.
4. *Local index.* Regularity makes each zero nondegenerate, and in numeraire coordinates the index of $-Z_\omega$ at a nondegenerate zero $p$ is $\operatorname{sign} \det\bigl(-J_\omega(p)\bigr)$.
5. *Corollaries.* A finite sum of terms $\pm 1$ that equals $1$ has an odd number of terms; if every term is $+1$, there is exactly one term.

## Sources

- Egbert Dierker, "Two Remarks on the Number of Equilibria of an Economy", *Econometrica* 40(5):951–953, 1972, [doi:10.2307/1912091](https://doi.org/10.2307/1912091).
