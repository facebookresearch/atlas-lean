# Largest possible endpoint atom from finitely many interval moments

Let $\mu$ be a finite positive Borel measure with infinite support contained in $[a,b]$, $a<b$, and let $m_j=\int t^j\,d\mu(t)$. For $n\ge1$, consider all positive measures $\nu$ on $[a,b]$ with these same moments for $0\le j\le 2n$. With $H=(m_{i+j})_{0\le i,j\le n}$ and $v(t)=(1,t,\ldots,t^n)^{\mathsf T}$, the greatest possible mass at the left endpoint is

$$
 M_n=\max_\nu\nu(\{a\})=\frac{1}{v(a)^{\mathsf T}H^{-1}v(a)}.
$$

There is exactly one maximizing measure. Define $p(t)=M_n v(t)^{\mathsf T}H^{-1}v(a)$. Its $n$ zeros are distinct and interior. With $t_0=a$ and $t_1,\ldots,t_n$ these zeros, write $l_i$ for the cardinal polynomial of degree at most $n$ satisfying $l_i(t_j)=\delta_{ij}$. The maximizer puts mass $\int l_i^2\,d\mu>0$ at $t_i$, and no mass elsewhere. In particular all its nodes and weights are determined by the given moments. As further moments of the same $\mu$ are included, $M_n$ decreases non-strictly to $\mu(\{a\})$.

## Depends on

- [Evaluated Lagrange basis polynomial](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md): the cardinal polynomials $l_i$, for the $n+1$ distinct nodes $t_0=a,t_1,\ldots,t_n$.

## Proof depends on

- [Orthogonal polynomial for a weight](../../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md): orthogonality is taken with integration against the finite positive measure $(t-a)\,d\mu(t)$ in place of a weight density.

## Related topics

- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): gives uniqueness from the entire moment sequence; the finite-data problem here instead identifies the largest admissible endpoint mass.

## Expansion

A good expansion links:

- The Hankel moment matrix $(m_{i+j})_{0\le i,j\le n}$ of a finite positive measure with infinite support is positive definite (no page yet).
- The extremal property $\min\{\int p^2\,d\mu: \deg p\le n,\ p(a)=1\}=1/(v(a)^{\mathsf T}H^{-1}v(a))$, attained only by $p(t)=M_nv(t)^{\mathsf T}H^{-1}v(a)$ (no page yet).
- Orthogonal polynomials for a finite positive measure in place of a weight density, here $(t-a)\,d\mu(t)$, and their zeros (no page yet for a measure; Teschl, §10.3, Problem 10.4, printed p. 264, for orthogonal polynomials with a measure), with [Orthogonal polynomial for a weight](../../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md) and [Zeros of orthogonal polynomials](../../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/zeros-of-orthogonal-polynomials.md).
- Quadrature with one node fixed at the endpoint $a$ and $n$ free nodes, exact for polynomials of degree at most $2n$, with positive weights $\int l_i^2\,d\mu$ (no page yet), extending [Gaussian quadrature](../../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature.md) and [The weights of Gaussian quadrature are positive](../../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature-weights-are-positive.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=276), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §10.3, setup and final parenthetical note of Problem 10.4, printed p. 264, for orthogonal polynomials with a measure in place of a weight density.

- B. Simon, *The Christoffel–Darboux kernel*, arXiv:0806.1528v1, Theorem 9.2 for the variational minimum and minimizing polynomial; Theorem 6.5 and (6.17)–(6.22) for prescribed-node quadrature and its weights; Theorem 7.2, Remark 2, (7.5), and (7.6), (9.21) for the atom bound and its limit.
- NIST Digital Library of Mathematical Functions, version 1.2.9 (15 December 2026), §§18.2(i), (vi), (viii): the interval-measure hypotheses, simplicity and interior location of the zeros, and uniqueness up to scale of an orthogonality measure on a bounded interval. The last assertion concerns the full orthogonal-polynomial system, not uniqueness from finitely many moments alone.

For the finite-data problem, uniqueness of the maximizer follows from equality in the endpoint bound and the moment constraints on its resulting finite support. The explicit endpoint construction and this deduction are the part proved in the accompanying argument. The main result is derived here.
