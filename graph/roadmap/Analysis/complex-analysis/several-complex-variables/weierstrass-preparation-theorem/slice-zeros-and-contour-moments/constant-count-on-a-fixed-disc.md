# The slice zero count is constant on a fixed disc with zero-free boundary

**Lemma (Lebl, §6.2, proof of Theorem 6.2.3, pp. 170–171).** Let $n\ge1$ be an integer, let $V'\subset\mathbb C^{n-1}$ be an open polydisc, and let $D\subset\mathbb C$ be an open disc of positive radius centered at $0$. Suppose $f$ is holomorphic on an open set containing $V'\times\overline D$ and does not vanish on $V'\times\partial D$. Then the number of zeros in $D$ of $w\mapsto f(z',w)$, counted with multiplicity, is independent of $z'\in V'$.

## Proof

By the argument principle, the slice zero count at $z'$ is

$$N(z')=\frac{1}{2\pi i}\int_{\partial D}\frac{\partial_w f(z',\xi)}{f(z',\xi)}\,d\xi,$$

where the circle is oriented counterclockwise and $\partial_w$ denotes differentiation in the slice variable. The integrand is jointly continuous on $V'\times\partial D$ because the denominator is nonzero there. As $z'$ tends to any fixed parameter in $V'$, compactness of the circle makes the convergence of the integrands uniform on that circle. Thus $N$ is continuous. Since $N$ takes integer values and $V'$ is connected, $N$ is constant.

## Depends on

- [Open unit disc](../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): a polydisc is a product of discs.
- [Multiplicity of a root of $f = w$](../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): multiplicity within the one-variable slice.

## Proof depends on

- [Argument principle on a closed disc](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-closed-ball-general.md): the integral is an integer because it counts zeros with multiplicity and there are no poles.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.2, proof of Theorem 6.2.3, pp. 170–171, continuity and constancy of the count; Appendix B, Theorem B.25, p. 212, argument principle.
