# Lou–Nagylaki global dynamics of multiallelic migration–selection without dominance

For multiallelic migration–selection without dominance on a bounded habitat, Lou and Nagylaki proved global results: under explicit conditions all solutions converge to equilibria, alleles whose selection is dominated everywhere are lost, and slow diffusion yields equilibria near local optima of the selection field.

Let $\Omega \subset \mathbb{R}^d$ be a bounded smooth domain, let $n \ge 2$ alleles have frequencies $p_i(x,t) \ge 0$ with $\sum_i p_i = 1$, and let them evolve by $\partial_t p_i = \Delta p_i + \lambda p_i\big(r_i(x) - \bar r(x,t)\big)$ with no-flux boundary condition, where $r_i \in C(\overline\Omega)$ are allelic fitnesses (no dominance), $\bar r = \sum_j r_jp_j$ and $\lambda > 0$.

**Theorem (Lou and Nagylaki, 2006).** Under the hypotheses above, if allele $k$ is dominated by allele $j$ in the sense that $r_k(x) \le r_j(x)$ for all $x$ with strict inequality on a set of positive measure, then for every solution with $p_j(\cdot, 0) \not\equiv 0$

$$
\lim_{t \to \infty} \|p_k(\cdot, t)\|_{L^\infty(\Omega)} = 0,
$$

and, under the additional conditions of the authors, every solution converges to an equilibrium; as $\lambda \to \infty$ stable equilibria concentrate on alleles maximising $r_i(x)$ locally.

## Depends on

None.

## Proof depends on

- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiallelic semilinear parabolic system.
2. Lyapunov-type and comparison arguments.
3. Loss of alleles and convergence results.

## Sources

- [Y. Lou and T. Nagylaki, *Evolution of a semilinear parabolic system for migration and selection without dominance*, J. Differential Equations 225 (2006), 624–665](https://doi.org/10.1016/j.jde.2006.01.012)
