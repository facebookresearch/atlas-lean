# Frobenius expansion of a linear map on a plaintext slot

Let $m$ be a positive integer, $p$ a prime not dividing $m$ and $a\ge1$ an
integer. Set $A=\mathbb Z/p^a\mathbb Z$ and $d=\operatorname{ord}_m(p)$.
Take a monic factor $F$ of the $m$th cyclotomic polynomial over $A$ whose
reduction modulo $p$ is irreducible. Write $E=A[X]/(F)$ and let $\zeta$
be the class of $X$. The slot Frobenius $\sigma_E$ fixes $A$ and sends
$\zeta$ to $\zeta^p$.

For each $A$-linear map $M:E\to E$ there is a unique tuple
$(\theta_0,\ldots,\theta_{d-1})\in E^d$ such that

$$
M(y)=\sum_{f=0}^{d-1}\theta_f\sigma_E^f(y)\qquad(y\in E),
$$

where $\sigma_E^f$ denotes iteration starting with the identity at $f=0$.
If $M(E)=A$, then $\theta_f=\sigma_E^f(\theta_0)$ for
$1\le f<d$.

## Depends on

- [Multiplicative order modulo $n$](../../../../../NumberTheory/congruences/congruences-modular-arithmetic/primitive-roots-and-orders/primitive-roots-modulo-prime-powers/mul-ord-mod.md)
- [Plaintext Slots](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-slots.md)

## Proof depends on

- [Slot Factor nat Degree](../../../privacy-preserving-machine-learning/encrypted-inference/slot-factor-nat-degree.md)

## Sources

- Shai Halevi and Victor Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, article 7 (2021), [authors' version of 18 October 2020](https://shoup.net/papers/boot.pdf), §2.2, p. 4, and §2.4, pp. 5–6.
