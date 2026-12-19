# Interior Poisson evaluation is a bounded functional on the boundary Hardy space

Let $U\subseteq\mathbb C^n$ be a bounded domain with smooth boundary and fix $z\in U$. For $f\in H^2(\partial U)$ let

$$Pf(z)=\int_{\partial U} f(\zeta)P_U(z,\zeta)\,d\sigma(\zeta),$$

where $P_U$ is the Poisson kernel of $U$: for every continuous $\varphi$ on $\partial U$, the function $z\mapsto\int_{\partial U}\varphi(\zeta)P_U(z,\zeta)\,d\sigma(\zeta)$ is the harmonic function on $U$, continuous on $\overline U$, with boundary values $\varphi$. The map $f\mapsto Pf(z)$ is a bounded linear functional. On the boundary trace of a function holomorphic on $U$ and continuous on its closure it returns that function's value at $z$. This is not point evaluation at a boundary point of an $L^2$ class.

## Depends on

- [The boundary Hardy space as a closure of holomorphic traces](boundary-trace-closure.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Poisson reproduction for harmonic functions on smooth bounded domains](poisson-reproduction-on-smooth-bounded-domains.md)

## Expansion

The [Poisson reproduction formula](poisson-reproduction-on-smooth-bounded-domains.md) recovers the interior value from a continuous holomorphic trace because holomorphic functions are harmonic. The boundedness proof still needs a domain-general estimate establishing $P_U(z,\cdot)\in L^2(\partial U,d\sigma)$ for each fixed $z\in U$, so that Cauchy–Schwarz applies. Lebl, §5.3, p. 165, asserts continuity of the functional without giving this estimate.

## Related topics

- [Point evaluation as a bounded functional on the Hardy space](../hardy-eval-clm.md): the base model realizes evaluation on the unit disc by a functional on Taylor coefficients.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.3, Poisson integral, reproduction on continuous holomorphic traces and continuity of the evaluation functional, p. 165.
