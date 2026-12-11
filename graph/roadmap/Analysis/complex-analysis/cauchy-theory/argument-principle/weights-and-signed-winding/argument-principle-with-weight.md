# The argument principle with a holomorphic weight and signed indices

Let $\Gamma$ be a cycle homologous to zero in an open set $U\subseteq\mathbb C$. Let $f$ be meromorphic on $U$, with isolated zeros and poles, and neither zero nor infinite on the trace. For a holomorphic function $h$ on $U$,

$$\frac1{2\pi i}\int_\Gamma h(z)\frac{f'(z)}{f(z)}\,dz=\sum_a n(\Gamma;a)\,h(a)\,\operatorname{ord}_a f.$$

Sum over the zeros and poles with nonzero index; there are only finitely many such points. The order counts multiplicity positively at zeros and negatively at poles. In particular $h=1$ gives the difference of the zero and pole counts weighted by their winding numbers. The cycle need not be simple or positively oriented.

## Depends on

- [Winding number and null homology for a planar cycle](null-homologous-plane-cycle.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Meromorphic functions in the unit disc](../../../geometric-function-theory/collingwood-s-problem-on-asymptotic-values/is-meromorphic-in-disc.md): test meromorphicity locally; the weight is holomorphic even at the zeros and poles.

## Proof depends on

- [Residue of a holomorphically weighted logarithmic derivative](residue-of-a-weighted-logarithmic-derivative.md): each local residue is the signed order multiplied by the weight.
- [Winding numbers vanish near infinity](../../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): each closed path has zero winding sufficiently far away.

## Expansion

Attach the finite reduction for nonzero-index singularities and the residue theorem with arbitrary signed cycle indices used in Theorem 5.4.1, pp. 136–137 (Theorem 5.3.2, p. 132).

## Related topics

- [Argument principle for a simple closed curve](../argument-principle.md): the base statement counts unweighted zeros and poles for a positively oriented simple closed curve.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §5.4, Theorem 5.4.1 and the discussion and proof on pp. 136–137; §5.3, Theorem 5.3.2, p. 132.
