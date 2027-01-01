# Prime-power description of polynomials integral-valued on a fixed matrix

Let $D$ be a principal ideal domain with fraction field $K$, and fix a square matrix $A\in M_n(D)$. Write $\mu_A\in D[X]$ for its minimal polynomial over $K$: the monic polynomial of least degree annihilating $A$ in $M_n(K)$. Evaluation of $f=\sum_i c_iX^i\in K[X]$ means $f(A)=\sum_i c_i A^i$, with $A^0$ the identity matrix. Set

$$
\operatorname{Int}(A,M_n(D))=\{f\in K[X]: f(A)\in M_n(D)\}.
$$

For $d\in D$, let $N_d(A)=\{g\in D[X]:g(A)\in dM_n(D)\}$. Choose a set $\mathcal P$ containing one representative of each associate class of prime elements in $D$. For $p\in\mathcal P$ and $j\ge 1$, choose a monic polynomial $\nu_{p,j}$ of least degree **among monic members** of $N_{p^j}(A)$. Put $\nu_{p,0}=1$. For $m\ge0$ define

$$
I_{p,m}=\{m\}\cup\{j:0\le j<m,\ \deg\nu_{p,j}<\deg\nu_{p,j+1}\}.
$$

Thus a run of equal degrees through index $m$ is represented by its last index within the range $0,\ldots,m$.

There exist a finite subset $\mathcal P_A\subseteq\mathcal P$ and natural numbers $m_p$ for $p\in\mathcal P_A$ such that

$$
\operatorname{Int}(A,M_n(D))
=\mu_A K[X]+D[X]+
\sum_{p\in\mathcal P_A}\ \sum_{j\in I_{p,m_p}}
\frac{\nu_{p,j}}{p^j}\,D[X].
$$

The right side is a sum of $D[X]$-submodules of $K[X]$, not a direct-sum assertion. In particular, the multipliers of $\mu_A$ range over $K[X]$, whereas the multipliers of each displayed fraction range over $D[X]$.

## Depends on

- [Principal ideal ring and principal ideal domain](../../../../RingTheory/factorization-domains/principal-ideal-ring.md) specifies the hypothesis on $D$; [Prime elements in a commutative monoid with zero](../../../divisibility-and-gcd/prime-elements.md) gives the prime elements, with associates differing by multiplication by a [unit](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md) of $D$.
- [Fraction classes of an integral domain form a field](../../../rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) gives the fraction field $K$, with $D\subseteq K$ through the canonical embedding.
- [Scalar polynomials taking integral matrix values](../integer-valued-polynomials-on-matrix-rings/matrix-values.md) defines $\operatorname{Int}(S,M_n(D))$; here $S=\{A\}$, and a principal ideal domain is an integral domain.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) supplies the scalar polynomial rings over $D$ and $K$, with $D[X]$ included in $K[X]$ coefficientwise.
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md) supplies reduction modulo $p^jD$: membership in $N_{p^j}(A)$ means that evaluation vanishes after entrywise reduction to that quotient.

## Proof depends on

- For coprime $a,b\in D$, Lemma 2.9 (v3, pp. 5–6) gives $N_{ab}(A)=aN_b(A)+bN_a(A)$, separating the prime powers in a denominator.
- Outside the finitely many primes in the denominators of a rational canonical change of basis and its inverse, the reduction of $\mu_A$ remains minimal modulo $p$, so Corollary 3.8 gives $N_{p^\ell}(A)=\mu_A D[X]+p^\ell D[X]$ for $\ell\ge1$ (v3, pp. 19–20, 22).
- Corollary 2.23 (v3, p. 11) provides a cutoff $m$ at each prime $p$ such that $N_{p^{m+k}}(A)=\mu_A D[X]+p^kN_{p^m}(A)$ for all $k\ge0$.
- Theorem 2.19 (v3, p. 9) generates $N_{p^m}(A)$ over $D[X]$ by the polynomials $p^{m-j}\nu_{p,j}$ with $j\in I_{p,m}$.

## Expansion

Formalize Theorem 4.3 as equality of the two sets in $K[X]$, keeping the prime-power conditions on the numerator polynomials and the coefficient rings of the summands explicit.

## Sources

- Roswitha Rissner, [*Null ideals of matrices over residue class rings of principal ideal domains*](https://doi.org/10.1016/j.laa.2016.01.004), *Linear Algebra and its Applications* **494** (2016), 44–69. Locators for [arXiv:1506.02172v3](https://arxiv.org/pdf/1506.02172v3): Definition 2.1, p. 4; Convention 2.7, p. 5; the index-zero convention, p. 8; Definition 2.16, p. 9; the ring for a single matrix, §4, p. 20; Theorem 4.3 and its proof, pp. 21–23.
- Related: [A companion matrix tests the whole characteristic-polynomial class](https://github.com/facebookresearch/atlas-lean/blob/382197f9c194649693fa65d4f513e4cbf677d980/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/integer-valued-polynomials-on-matrix-rings/fixed-class-test.md) tests a family of matrices rather than a prescribed matrix; [testing integral values on algebraic integers of exact degree (#47986)](https://github.com/facebookresearch/atlas-lean/pull/47986) tests scalar values on algebraic integers rather than matrix entries.
