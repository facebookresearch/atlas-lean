# Indirect Coulomb energy of a state

Let $N\ge 1$ be an integer and let $\mathbb P$ be a probability measure on $(\mathbb R^3)^N$ invariant under permutations of the particles. For the first coordinate projection $\pi_1$, suppose $N(\pi_1)_\#\mathbb P=\rho\,dx$, with $\rho\ge 0$ in $L^1(\mathbb R^3)\cap L^{4/3}(\mathbb R^3)$. Assume the direct energy is finite:

$$
D(\rho)=\frac12\iint_{\mathbb R^3\times\mathbb R^3}\frac{\rho(x)\rho(y)}{|x-y|}\,dx\,dy<\infty.
$$

The **indirect Coulomb energy** is the expected pair cost less this direct energy:

$$
\mathcal E_{\mathrm{ind}}[\mathbb P]
=\int_{(\mathbb R^3)^N}\sum_{1\le j<k\le N}\frac{1}{|x_j-x_k|}\,d\mathbb P(x_1,\ldots,x_N)-D(\rho).
$$

The pair cost is zero for $N=1$ and infinite at a collision. The expectation may be $+\infty$, in which case so is the indirect energy.

## Depends on

- [Equal-marginal coupling](../../../MeasureTheory/optimal-transport/monge-minimizers-for-multimarginal-coulomb-trans/is-equal-marginal-coupling.md): common marginal $\rho\,dx/N$
- [Coulomb energy of a transport plan](../../../MeasureTheory/optimal-transport/monge-minimizers-for-multimarginal-coulomb-trans/coulomb-energy.md): expected pair cost
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): density class
- [Euclidean Riesz potential](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/euclidean-riesz-potential.md): direct term, $n=3$ and $\alpha=2$

## Proof depends on

None.

## Sources

- [Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Improved Lieb-Oxford bound on the indirect and exchange energies*, Lett. Math. Phys. (2022); numbers from arXiv:2203.12473v3, §1, Eqs. (1)–(4)][lewin2022improved] (not read; unverified).

[lewin2022improved]: https://arxiv.org/abs/2203.12473v3
