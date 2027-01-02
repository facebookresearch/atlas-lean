# Mode estimates for the Gaussian nonlinear Kuramoto flow

Let $g$ be the standard Gaussian density, $0<K<2/(\pi g(0))$, and fix an integer $\beta\ge0$. For a solution with initial phase probability law $h$ independent of frequency, write, for integers $n,j\ge1$,

$$
b_j(t)=\sup_{\|\phi\|_{\beta,n}=1}
\left|\langle\iota(Z_j(t,\cdot))\mid\phi^*\rangle\right|,
\qquad \phi\in\operatorname{Exp}_+(\beta,n).
$$

There are $M,a>0$ independent of $h,j,n$ such that for $0\le s<t$ the following bounds hold:

$$
b_1(t)\le Me^{-a(t-s)}b_1(s)+\frac{KM}{2}\int_s^t e^{-a(t-u)} b_1(u)b_2(u)\,du,
$$

and for $j\ge 2$,

$$
b_j(t)\le Me^{-ja(t-s)}b_j(s)+\frac{jKM}{2}\int_s^t e^{-ja(t-u)} b_1(u)\big(b_{j-1}(u)+b_{j+1}(u)\big)\,du.
$$

## Depends on

- [Continuum Kuramoto flow and order parameter](continuum-kuramoto-flow.md)
- [Analytic test spaces](kuramoto-test-spaces.md)

## Proof depends on

- [Kuramoto moment hierarchy](kuramoto-moment-hierarchy.md)
- [Resonance expansion of the linearized flow](kuramoto-resonance-expansion.md)
- [Range of the test pairing](kuramoto-test-pairing.md)

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), (5.35), Theorem 5.10(iii), Propositions 5.13(i) and 5.14, and proof of Theorem 6.1, (6.6)–(6.7).
