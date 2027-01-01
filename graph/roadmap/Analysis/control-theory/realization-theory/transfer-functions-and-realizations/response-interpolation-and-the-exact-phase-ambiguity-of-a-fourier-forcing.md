# Response interpolation and the exact phase ambiguity of a Fourier forcing

Fix integers $N,k\ge 1$ and a bank $A$ of $2N+1$ distinct known positive real rates.
Let $J=\{-N,\ldots,N\}$ and consider a real trigonometric polynomial

$$
f(t)=\sum_{j\in J}c_j e^{ijt},\qquad c_{-j}=\overline{c_j}.
$$

For each $a>0$, the equation $y_a'+a y_a=f$ has a unique $2\pi$-periodic solution,

$$
y_a(t)=\sum_{j\in J}\frac{c_j e^{ijt}}{a+ij}.
$$

The order-$k$ record consists only of the simultaneous mixed moments

$$
M_\ell(a_1,\ldots,a_\ell)=\frac{1}{2\pi}\int_0^{2\pi}
\prod_{r=1}^{\ell} y_{a_r}(t)\,dt,
\qquad 1\le\ell\le k,\quad (a_1,\ldots,a_\ell)\in A^\ell.
$$

At $k=1$ the record consists of the individual means $M_1(a)=c_0/a$.
For $k\ge 2$ it also includes mixed moments, not just marginal moments. Rates may
repeat within a tuple, and all factors use the same time rather than independently
sampled times. No time history is observed.

The record determines every complex product $c_{j_1}\cdots c_{j_\ell}$ with
$j_r\in J$, $1\le\ell\le k$ and $\sum_r j_r=0$, including its phase when nonzero.
Conversely, these products determine all the moments above, even for tuples drawn
from any additional positive rates. The bank size is sufficient, not asserted minimal.

For $k\ge 2$ the record determines $c_0$, every $|c_j|$ and the active positive support
$S=\{j\in\{1,\ldots,N\}:c_j\ne 0\}$. Define the integer relation groups

$$
L=\left\{h\in\mathbb Z^S:\sum_{j\in S}j h_j=0\right\},\qquad
L_k=\left\langle h\in L:\sum_{j\in S}|h_j|\le k\right\rangle_{\mathbb Z}.
$$

A partner is a real trigonometric polynomial of degree at most $N$ with the same
record. For $k\ge 2$ and fixed $f$, the following map is a bijection from partners
modulo time translation $t\mapsto t+\theta$ to $\operatorname{Hom}(L/L_k,\mathbb T)$,
where $\mathbb T=\{z\in\mathbb C:|z|=1\}$ under multiplication. A partner with
coefficients $d_j$ gives the character

$$
h+L_k\longmapsto\prod_{j\in S}(d_j/c_j)^{h_j}.
$$

For empty $S$ we have $L=L_k=\{0\}$ and there is just one partner class.

## Depends on

- [Fourier series of a square-integrable function converge in $L^2$](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the normalized complex Fourier coefficients on the circle.
- [Fourier characters at period $2\pi$](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-coe-two-pi.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md): use the additive groups $L_k\subseteq L$.

## Proof depends on

- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Derivative of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [A zero derivative on an interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [Lagrange interpolant](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md): the real interpolation data at the rates.
- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md): evaluate the interpolating polynomial over $\mathbb C$.
- [Integral of a Fourier character](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md)
- [Writing the gcd of a finite family as a linear combination](../../../../RingTheory/factorization-domains/b-zout-rings-and-domains/gcd-of-a-finite-family.md)
- [Inducing a homomorphism on a quotient group](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md)
- [A phase chosen in one turn](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-argument-of-a-complex-number/a-phase-chosen-in-one-turn.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162 (not read; unverified), for the complex Fourier expansion, coefficient normalization and orthogonality.

The main result is derived here.
