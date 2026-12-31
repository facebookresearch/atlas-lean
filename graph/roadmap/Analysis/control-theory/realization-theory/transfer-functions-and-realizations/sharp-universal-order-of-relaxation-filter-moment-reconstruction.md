# Sharp universal order of relaxation-filter moment reconstruction

Let $N\ge 1$ be an integer. Fix any $2N+1$ distinct known positive rates. For an unknown
real trigonometric polynomial $f(t)=\sum_{j=-N}^N c_j e^{ijt}$ of degree at most $N$,
let $y_a$ be the $2\pi$-periodic solution of $y_a'+a y_a=f$ for each rate $a$.
At integer order $k\ge 1$ observe only

$$
\frac{1}{2\pi}\int_0^{2\pi}y_{a_1}(t)\cdots y_{a_\ell}(t)\,dt
$$

for every $1\le\ell\le k$ and every tuple of the chosen rates, including repetitions.
All factors in a product are evaluated at the same time.

For $k\ge 2$, let $S=\{j\in\{1,\ldots,N\}:c_j\ne 0\}$ and set

$$
L=\left\{h\in\mathbb Z^S:\sum_{j\in S} jh_j=0\right\},\qquad
L_k=\left\langle h\in L:\sum_{j\in S}|h_j|\le k\right\rangle_{\mathbb Z}.
$$

For $k\ge 2$ the record determines $f$ among all real trigonometric polynomials of
degree at most $N$, up to a common time translation, if and only if $L_k=L$. This is
equality of integer groups, not a test on their real spans. It includes the empty support.

The least order that guarantees this identification for **every** such $f$ is

$$
k_{\min}(N)=\begin{cases}2&N=1,\\2N-1&N\ge 2.\end{cases}
$$

For $N\ge 2$ the support $\{N-1,N\}$ already requires order $2N-1$. There is no claim
that the number of rates is minimal.

## Depends on

- [Response interpolation and the exact phase ambiguity of a Fourier forcing](response-interpolation-and-the-exact-phase-ambiguity-of-a-fourier-forcing.md): the periodic responses, moment record, and relation groups.

## Proof depends on

- [Writing the gcd of a finite family as a linear combination](../../../../RingTheory/factorization-domains/b-zout-rings-and-domains/gcd-of-a-finite-family.md)
- [Structure of finitely generated abelian groups in invariant factor form](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md)
- [Equality of unit-circle exponentials](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162 (not read; unverified), for the complex Fourier expansion, coefficient normalization and orthogonality.

The main result is derived here.
