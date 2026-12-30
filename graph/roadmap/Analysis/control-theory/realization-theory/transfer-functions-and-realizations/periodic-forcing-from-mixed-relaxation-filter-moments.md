# Periodic forcing from mixed relaxation-filter moments

Let $f(t)=\sum_{j=-N}^N c_j e^{ijt}$ be an unknown real trigonometric polynomial, $N\ge1$, with $c_{-j}=\overline{c_j}$. For each of $2N+1$ distinct known positive rates $a$, use the periodic steady response of $y_a'+a y_a=f$ on the circle of period $2\pi$. No time history is observed. Instead the order-$k$ record consists of the simultaneous mixed averages

$$\frac1{2\pi}\int_0^{2\pi} y_{a_1}(t)\cdots y_{a_l}(t)\,dt,\qquad 1\le l\le k,$$

for **all** tuples of rates from the bank, allowing repeated rates. Separate marginal moments, or products sampled at independently chosen times, are not this record. The rate count is sufficient; it is not asserted minimal.

The record determines every zero-sum Fourier monomial $c_{j_1}\cdots c_{j_l}$ with $l\le k$ and $j_1+\cdots+j_l=0$, including its complex phase. Conversely these monomials give the whole record, even if additional rates are used. For $k\ge2$ this determines the mean and the magnitudes, hence also the active positive frequencies $S=\{1\le j\le N:c_j\ne0\}$. Write

$$L=\{h\in\mathbb Z^S:\sum_{j\in S} j h_j=0\},\qquad L_k=\langle h\in L:\sum_{j\in S}|h_j|\le k\rangle_{\mathbb Z}.$$

For $k\ge2$, call partners of $f$ the real trigonometric polynomials of degree at most $N$ with the same order-$k$ record. Given one realization, its partners **modulo a common time translation** are parametrized without duplication by $\operatorname{Hom}(L/L_k,\mathbb T)$, where $\mathbb T$ is the group of unit complex numbers. Thus the exact support-dependent uniqueness test is $L_k=L$, as an integer lattice, not merely equality of real spans. The least order guaranteeing identification up to translation for **all** such forcings is $2N-1$ if $N\ge2$, and two if $N=1$.

## Depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the complex Fourier coefficients $c_j$ and the orthonormal circle characters.

## Proof depends on

- [Lagrange interpolant](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md): recovering each term $c_je^{ijt}$ from the responses at the $2N+1$ rates.

## Expansion

- The periodic steady response $y_a(t)=\sum_jc_je^{ijt}/(a+ij)$ of $y_a'+ay_a=f$ for $a>0$.
- The structure of $\mathbb Z^S/L$ through a Bézout vector of $S$, and the characters of finitely generated abelian groups (extension from a direct summand, nontrivial characters of nonzero groups).
- The length bound $2N-1$ for primitive zero-sum words with terms in $\{\pm1,\ldots,\pm N\}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the complex Fourier expansion, coefficient normalization and orthogonality.

The main result is derived here.
