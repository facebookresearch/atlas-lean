# Embedding degree at most six for supersingular elliptic curves

Let $q=p^n$ with $p$ prime and $n\ge 1$ an integer. Let $E$ be an elliptic
curve over $\mathbb F_q$ that is supersingular, meaning that its geometric
$p$-torsion is trivial. Write $\pi_q$ for the $q$th-power Frobenius on $E$
and $[s]$ for multiplication by an integer $s$. Let $e$ be the exponent of
$E(\mathbb F_q)$, the least positive integer killing every rational point.

There are $m\in\{1,2,3,4,6\}$ and $s\in\mathbb Z$ such that

$$
\pi_q^m=[s]\quad\text{in }\operatorname{End}(E),\qquad e\mid q^m-1.
$$

One can choose $m$ by the [trace table](powers-of-supersingular-frobenius-roots.md)
for $t=q+1-\#E(\mathbb F_q)$. With this choice, $m=3$ only if $q$ is a
square, $m=4$ only if $p=2$, and $m=6$ only if $p=3$. Otherwise $m$ is
$1$ or $2$.

For **every** prime $r$ dividing $\#E(\mathbb F_q)$, the same $m$ satisfies

$$
r\ne p,\qquad r\mid q^m-1,\qquad
k(q,r)=\min\{j\in\mathbb Z_{\ge 1}:r\mid q^j-1\}\le 6.
$$

Here $k(q,r)$ is the embedding degree, the multiplicative order of $q$
modulo $r$. If the rational point group is trivial, $e=1$ and there are no
such primes; the endomorphism identity still holds.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)
- [The trace table](powers-of-supersingular-frobenius-roots.md)
- [Isogenies and integer multiplication](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Frobenius maps](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [Composition of isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp.md)
- [Embedding degree](../../../../ComputerScience/cryptography/public-key/advanced-encryption-and-pairings/embedding-degree-and-pairing-attacks/embedding-degree.md)
- [Multiplicative order modulo an integer](../../../../NumberTheory/congruences/congruences-modular-arithmetic/primitive-roots-and-orders/primitive-roots-modulo-prime-powers/mul-ord-mod.md)

## Proof depends on

- [A scalar power of supersingular Frobenius](scalar-power-of-supersingular-frobenius.md), for $\pi_q^m=[s]$ and $s^2=q^m$
- [The $q$th power fixes each element of $\mathbb F_q$](../../../../FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md), so $[s-1]$ kills each rational point; the factorization $q^m-1=(s-1)(s+1)$ works for either sign of $s$
- [Cauchy's theorem](../../../../GroupTheory/permutation-groups/symmetric-groups/cauchy-theorem-groups.md), for a rational point of order $r$
- [Order of a residue](../../../../NumberTheory/congruences/congruences-modular-arithmetic/primitive-roots-and-orders/mul-ord-mod-eq-order-of-nat-cast.md), for the least positive exponent

## Sources

- ATLAS, *Supersingular curves have small embedding degree* (`af_2b9579a8f8d1a1b35d87e9d0`), statement and Expansion. The expansion assumes the [scalar identity](scalar-power-of-supersingular-frobenius.md) in the argument for the exponent and describes the corollary as an exercise. Its book citation is S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843, [extended and corrected version 2.0](https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html), Corollary 9.11.9 and Theorem 26.4.2 (not read; unverified).
