# Generic competitive exclusion at fixed densities

Let $n > k \ge 0$ be integers. Suppose $n$ consumers interact through $k$ limiting
factors $R \in \mathbb{R}^k$ and have affine per capita growth rates given by
$BR-m$, where $B \in \mathbb{R}^{n \times k}$ and $m \in \mathbb{R}^n$.
At any equilibrium with every consumer density strictly positive, the factor
levels must satisfy

$$
BR=m.
$$

There is a closed set of Lebesgue measure zero in the joint parameter space
$\mathbb{R}^{n \times k} \times \mathbb{R}^n$ outside which this system has no
solution in $\mathbb{R}^k$. Thus for generic $(B,m)$ there is no such equilibrium.
The condition on $R$ is necessary, not a prescription for the dynamics of the factors.

## Depends on

- [Consumer growth through shared limiting factors](limiting-factors-and-consumer-growth.md)

## Proof depends on

- [Nonzero polynomials over nondiscrete fields have Haar-null zero sets](../../../../MeasureTheory/lebesgue-measure/null-sets/zero-sets-of-polynomials/measure-set-of-eval-eq-zero-of-ne-zero.md)

## Expansion

Separate the generic inconsistency of the rectangular linear system from the
necessary condition for a positive equilibrium of the consumer equations.

## Sources

Armstrong and McGehee trace the principle to Volterra (1928) on p. 151 and
discuss the assumptions of the early models in Section 1, p. 154. They credit
the hyperplane count to MacArthur and Levins in Section 5, p. 162. The closed
null set formulation is derived here. It concerns existence of an equilibrium,
not the separate question of attraction in Section 5.

- R. A. Armstrong and R. McGehee, Competitive exclusion, Am. Nat. 115 (1980), 151–170, Introduction and Sections 1 and 2. <https://doi.org/10.1086/283553>
- R. MacArthur and R. Levins, Competition, habitat selection, and character displacement in a patchy environment, Proc. Natl. Acad. Sci. USA 51 (1964), 1207–1210. <https://doi.org/10.1073/pnas.51.6.1207>
