# The argument principle with a holomorphic weight and signed indices

Let $\Gamma$ be a cycle homologous to zero in an open set $U\subseteq\mathbb C$. Let $f$ be meromorphic on $U$, with neither a zero nor a pole on the trace. For a holomorphic function $h$ on $U$,

$$\frac1{2\pi i}\int_\Gamma h(z)\frac{f'(z)}{f(z)}\,dz=\sum_a n(\Gamma;a)\,h(a)\,\operatorname{ord}_a f.$$

Sum over the zeros and poles with nonzero index; there are only finitely many such points. The order counts multiplicity positively at zeros and negatively at poles. In particular $h=1$ gives the difference of the zero and pole counts weighted by their winding numbers. The cycle need not be simple or positively oriented.

## Depends on

- [Holomorphic function](../../../cauchy-riemann-equations/holomorphic-function.md)
- [Winding number and null homology for a planar cycle](null-homologous-plane-cycle.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Meromorphic function on a region](../../isolated-singularities/meromorphic-function-on-a-region.md)
- [Order of a meromorphic function at a point](../../isolated-singularities/meromorphic-order-at.md)
- [Logarithmic derivative of a complex function](../complex-logarithmic-derivative.md)
- [Finite set](../../../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [The residue as a circle integral](../../residue-theorem/residue-eq-circle-integral.md)
- [Cauchy's theorem for cycles](../../../the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md)
- [Order of a meromorphic function as a local factorisation](../../local-normal-form-of-holomorphic-functions/meromorphic-order-eq-int-iff.md)
- [Residue of a holomorphically weighted logarithmic derivative](residue-of-a-weighted-logarithmic-derivative.md)
- [Winding numbers vanish near infinity](../../../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md)
- [The residue theorem with signed winding numbers for a cycle](../../residue-theorem/the-residue-theorem-with-signed-winding-numbers-for-a-cycle.md)

## Expansion

- Finiteness of the set $S$ of zeros and poles of $f$ with nonzero index.
- Existence of an open set $V\subseteq U$ such that $\Gamma$ is a cycle in $V$ homologous to zero in $V$ and every zero or pole of $f$ in $V$ has nonzero index (Exercises 5.4.1–2, p. 138).

## Related topics

- [Argument principle for a simple closed curve](../argument-principle.md): the base statement counts unweighted zeros and poles for a positively oriented simple closed curve.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §5.4, Theorem 5.4.1 and the discussion and proof on pp. 136–137; §5.3, Theorem 5.3.2, p. 132. The proofs of the two reductions are assigned in Exercises 5.4.1–2, p. 138.
