# Irrational Schrödinger evolution and the circle translation algebra

On $H=L^2(\mathbb R/(2\pi\mathbb Z);\mathbb C)$, with the normalized length measure $dx/(2\pi)$, let $e_n(x)=e^{inx}$ for $n\in\mathbb Z$, let $T_a f(x)=f(x-a)$ for real $a$, and let $\mathcal A$ be the **operator-norm closure** of all finite complex linear combinations of the translations $T_a$. Let $U(t)$ be the free propagator for $i u_t=-u_{xx}$ on this circle, the unitary operator with $U(t)e_n=e^{-itn^2}e_n$ for every $n$. For $B,C\in\mathcal A$ denote their Fourier multipliers by $b_n,c_n$: one has $Be_n=b_ne_n$ and $Ce_n=c_ne_n$.

If $t/\pi$ is irrational, then

$$
 \|B+C U(t)\|_{H\to H}=\sup_{n\in\mathbb Z}\bigl(|b_n|+|c_n|\bigr).
$$

In particular $\|U(t)-B\|=1+\|B\|$ for every $B\in\mathcal A$. The distance from $U(t)$ to $\mathcal A$ is exactly one, and the zero operator is its unique closest element. No independence condition is imposed on the spatial translation angles.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](t.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Parseval's identity on the circle](../convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Fourier series of a square-integrable function converge in L²](../convergence-of-fourier-series/fourier-series-converges-in-l2.md)

## Related topics

- [Convolutions and linear combinations of translates have the same closure](closure-convolution-set-eq-closure-trans.md): the closures in that statement are taken in the function norm for translates of a fixed input. The closure here is in operator norm on all inputs.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the complex periodic Fourier modes, coefficients and Parseval identity. The main result is derived here.
