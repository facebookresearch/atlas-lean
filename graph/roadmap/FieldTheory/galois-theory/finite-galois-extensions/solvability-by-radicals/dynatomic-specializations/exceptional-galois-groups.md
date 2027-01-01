# Finiteness of exceptional rational Galois specializations for the dynatomic polynomials of $X^2+t$ at periods 5, 6, 7 and 9

Let $t$ be an indeterminate and put $\phi(X)=X^2+t$. For a positive integer $n$, its $n$th dynatomic polynomial is the polynomial in $\mathbb Q[t,X]$ given by

$$
\Phi_n(t,X)=\prod_{d\mid n}\bigl(\phi^{\circ d}(X)-X\bigr)^{\mu(n/d)}.
$$

Here $\phi^{\circ d}$ means $d$ successive compositions, not the $d$th power of the polynomial. The formula defines $\Phi_n$ before specialization: for $c\in\mathbb Q$, evaluate its coefficients in $\mathbb Q[t]$ at $t=c$, leaving $X$ as the polynomial variable.

Write $G_n$ for the Galois group of the splitting field of $\Phi_n(t,X)$ over $\mathbb Q(t)$, and $G_{n,c}$ for the Galois group of the splitting field of $\Phi_n(c,X)$ over $\mathbb Q$. A rational parameter is exceptional if these groups are not isomorphic. Thus Krumm's exceptional set is

$$
E_n=\{c\in\mathbb Q:G_{n,c}\not\cong G_n\}.
$$

**Theorem 1.4 (Krumm).** For each $n\in\{5,6,7,9\}$, the set $E_n$ is finite. No rational parameters are removed in advance from the definition of $E_n$.

## Depends on

- The [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) supplies the integer exponents in (1.1); factors with exponent $-1$ occur in the denominator before cancellation.
- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md) applies first with coefficient field $\mathbb Q(t)$ and then with coefficient field $\mathbb Q$. In either case `Polynomial.Gal` denotes the automorphism group of the splitting field fixing its coefficient field.
- [The Galois group acts faithfully on the roots](../../galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md) realizes these groups as permutation groups; the comparison in $E_n$ asks for a group isomorphism, not an identification of the two sets of roots.

## Proof depends on

- Lemma 2.1 gives a finite set $B\subset\mathbb P^1(\mathbb Q)$ such that each $c\in E_n\setminus B$ lifts to a rational point on a quotient curve whose function field corresponds, under [The order-reversing Galois correspondence](../../galois-correspondence-and-fixed-fields/finite-galois-correspondence.md), to one of finitely many representatives of the conjugacy classes of maximal proper subgroups of $G_n$ (v2, p. 4).
- [Faltings' theorem (Mordell conjecture)](../../../../../AlgebraicGeometry/arithmetic-geometry/faltings-s-theorem/faltings.md), as recalled in Lemma 2.1, makes the rational point set of each such smooth projective curve finite if its genus exceeds one (v2, p. 4).
- Propositions 2.2 and 2.4 allow the genus test to be made over $\overline{\mathbb Q}(t)$: extending the constants preserves the generic Galois group up to isomorphism and preserves the genera of corresponding fixed fields (v2, pp. 4–6).
- For $n=5$, Krumm computes the genera for all eight maximal-subgroup classes and finds that each is at least two (Theorem 6.6, v2, p. 21).
- For $n=6$, Krumm computes the genera for eleven classes; the minimum is two (Theorem 6.12, v2, pp. 24–25).
- For $n=7$ and $n=9$, Krumm uses lower bounds rather than exact genera; the smallest bounds obtained are six and four, respectively (Theorem 7.5, v2, p. 28).
- [Geometric genus criterion for finite dynatomic exceptional sets](geometric-genus-criterion.md)

## Expansion


The arithmetic and geometric genus criteria and the extension-of-constants argument now have separate pages. It remains to explain the maximal-subgroup analysis and derive the exact genera for periods $5$ and $6$ and the lower bounds for periods $7$ and $9$.

## Sources

- David Krumm, *A finiteness theorem for specializations of dynatomic polynomials*, *Algebra & Number Theory* **13** (2019), no. 4, 963–993. DOI: `10.2140/ant.2019.13.963`. Locators for [arXiv:1805.11152v2](https://arxiv.org/pdf/1805.11152v2): §1, (1.1) and $E_n$, p. 2, and Theorem 1.4, p. 3; §2, Lemma 2.1 and Propositions 2.2 and 2.4, pp. 4–6; §§6–7, Theorems 6.6, 6.12 and 7.5, pp. 21, 24–25 and 28.
