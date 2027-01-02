# Testing one matrix class on the root multiset

Let $D$ be an **integrally closed domain** with fraction field $K$, let $p\in D[X]$ be monic of degree $n\ge1$, and list its roots $\alpha_1,\ldots,\alpha_n$ with multiplicity in a splitting field $F$ over $K$. Let $D_F$ denote the integral closure of $D$ in $F$. For $f=g/d$ with $g\in D[X]$ and $d\in D\setminus\{0\}$, the following are equivalent:

- $f$ takes every matrix in $M_n^p(D)$ into $M_n(D)$.
- For every $0\le k<n$ and every choice of $k+1$ distinct indices $i_0,\ldots,i_k$ from $1,\ldots,n$, one has $\Phi^k g(\alpha_{i_0},\ldots,\alpha_{i_k})\in dD_F$.

Equivalently the corresponding divided differences of $f$ are integral over $D$. Distinct indices need not give distinct root values. No irreducibility of $p$ is assumed.

## Depends on

- [Scalar polynomials taking integral matrix values](matrix-values.md)
- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)
- [Divided differences as formal polynomial quotients](formal-divided-difference.md)
- [Symmetry of polynomial divided differences](divided-difference-symmetry.md)
- [Reading route: core graduate commutative algebra](../../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §6, for an integrally closed domain inside its fraction field.
- [The elements integral over a commutative ring form a subalgebra](../../../../RingTheory/integral-extensions/algebraic-integers-ring.md)
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)

## Proof depends on

- [Descending modular divisibility by a monic polynomial](monic-contraction.md)
- [A companion matrix tests the whole characteristic-polynomial class](fixed-class-test.md)
- [Newton coefficients on an ordered list with repetitions](newton-coefficients.md)
- [Reading route: core graduate commutative algebra](../../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §6, for an integrally closed domain inside its fraction field.
- [The elements integral over a commutative ring form a subalgebra](../../../../RingTheory/integral-extensions/algebraic-integers-ring.md)
- [One root ordering suffices for the fixed matrix class](one-ordering-root-test.md)

## Expansion

Use the [single-ordering test](one-ordering-root-test.md) for sufficiency: the hypotheses on all root selections include the successive prefixes of any one ordering. For necessity, use the fixed-class test to obtain modular divisibility over $D$, extend it to $D_F$, and order the roots with the chosen indices first. Read off the required divided difference as the Newton coefficient of order $k$.

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §4, Proposition 4.1, pp. 565–566, and Remark 4.1, p. 566; §3, Remark 3.2, p. 564, for descent from the splitting field.
