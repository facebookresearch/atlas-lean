# The number of skew braces of squarefree order with prescribed group types

Let $n\ge1$ be squarefree, meaning that no prime square divides $n$. Fix two groups of order $n$: $A$ is the prescribed **additive** group and $M$ the prescribed **multiplicative** group. The count $b(M,A)$ is taken up to brace isomorphism among skew left braces $(B,+,*)$ whose multiplicative group is isomorphic to $M$ and whose additive group is isomorphic to $A$. The law is $a*(b+c)=(a*b)+(-a)+(a*c)$, in that order; addition need not be commutative. An isomorphism of braces is one bijection preserving both laws.

Use the squarefree-group presentations of Lemma 2.1:

$$
G(d,e,k)=\langle\sigma,\tau\mid\sigma^e=\tau^d=1,\ \tau\sigma\tau^{-1}=\sigma^k\rangle.
$$

Here $d,e$ are positive integers with $de=n$ and $\gcd(d,e)=1$, and $k$ represents a unit modulo $e$ of multiplicative order $d$. Choose $A\cong G(d,e,k)$ and $M\cong G(\delta,\epsilon,\kappa)$, with the corresponding conditions $\delta\epsilon=n$, $\gcd(\delta,\epsilon)=1$ and $\operatorname{ord}_{\epsilon}(\kappa)=\delta$. Set

$$
z=\gcd(k-1,e),\quad g=e/z,\qquad
\zeta=\gcd(\kappa-1,\epsilon),\quad \gamma=\epsilon/\zeta,\qquad
w=\varphi(\gcd(\delta,d)).
$$

**Theorem (Alabdali–Byott, Theorem 2.2).** With $\omega(g)$ the number of distinct prime divisors of $g$ and $\varphi$ Euler’s totient,

$$
b(M,A)=\begin{cases}
2^{\omega(g)}\,w & \text{if }\gamma\mid e,\\
0 & \text{if }\gamma\nmid e.
\end{cases}
$$

Thus the prime-factor count uses $g$ from the additive group, whereas the divisibility test uses $\gamma$ from the multiplicative group. The conventions $\omega(1)=0$ and $\varphi(1)=1$ include order one. The count is of brace classes, not of labelled multiplications on a chosen set.

## Depends on

- [Skew brace](../is-skew-brace.md) gives the compatibility between the two group laws. In counting $b(M,A)$, an [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) for the additive groups must also preserve multiplication to be a brace isomorphism.
- [A group of squarefree order is a semidirect product of two cyclic groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/a-group-of-squarefree-order-is-a-semidirect-product-of-two-cyclic-groups.md) gives the underlying group structure; in the presentation used here, conjugation by $\tau$ raises $\sigma$ to the $k$th power, and [Multiplicative order modulo $n$](../../../../NumberTheory/congruences/congruences-modular-arithmetic/primitive-roots-and-orders/primitive-roots-modulo-prime-powers/mul-ord-mod.md) is applied with modulus $e$ to specify $d$.
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md) counts the invertible residue classes modulo $\gcd(\delta,d)$; the distinct primes counted by $\omega(g)$ divide $e/\gcd(k-1,e)$, not necessarily all of $n$.
- [Group given by generators and relations](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md) gives the meaning of the presentation $G(d,e,k)$ through which $A$ and $M$ are specified.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md) underlies the squarefree condition on $n$ and the count $\omega(g)$ of distinct prime divisors of $g$.

## Proof depends on

- Section 3 identifies brace classes with the orbits, under conjugation by $\operatorname{Aut}(A)$, of subgroups isomorphic to $M$ that act regularly (freely and transitively) on $A$ in the [Holomorph of a group](../../../../GroupTheory/automorphisms/automorphism-groups/elementary-examples-and-holomorphs/holomorph-of-a-group.md).
- Proposition 4.1 and Lemma 4.2, recalled from the authors’ earlier work, rule out regular subgroups of the required type when $\gamma\nmid e$ and organize their generator pairs into $w$ families when $\gamma\mid e$.
- Formula (5.1) weights each regular subgroup by the reciprocal of its orbit size; using the [Orbit–stabilizer formula: the length of an orbit is the index of a stabilizer](../../../../GroupTheory/permutation-groups/group-actions/orbit-stabilizer-formula.md), Lemmas 5.1–5.2 compute the stabilizer indices prime by prime, giving the stated sum over the families.

## Expansion

Represent the two prescribed group types separately and count automorphism orbits of regular subgroups rather than counting the subgroups themselves.

## Related results

- [Brace laws on a fixed group up to isomorphism](https://github.com/facebookresearch/atlas-lean/blob/c7f84fd7654a879340986c59ad8bd41d5e75788c/graph/roadmap/Algebra/nonassociative-algebras/skew-braces/constructing-skew-braces-from-regular-subgroups/isomorphism-and-automorphism-conjugacy.md) identifies brace isomorphism with automorphism-conjugacy of regular subgroups; Theorem 2.2 evaluates the number of orbits in squarefree order.
- [When the two brace laws give the same element orders](https://github.com/facebookresearch/atlas-lean/blob/97081aa0ba4832dbcff39b5e790666a8535ffdad/graph/roadmap/Algebra/nonassociative-algebras/skew-braces/element-orders-in-finite-left-braces/matching-element-orders.md) compares individual orders in a finite left brace under a prime-power rank hypothesis rather than counting isomorphism classes.

## Sources

- Ali A. Alabdali and Nigel P. Byott, *Skew braces of squarefree order*, *Journal of Algebra and Its Applications* **20** (2021), no. 7, article 2150128. DOI: `10.1142/S0219498821501280`; Zbl 1476.16034. Locators for [arXiv:1910.07814v2](https://arxiv.org/pdf/1910.07814v2): Lemma 2.1 on pp. 2–3; (2.1)–(2.2) and Theorem 2.2 on p. 3; skew left braces, isomorphisms and the regular-subgroup description in §3, pp. 3–4; Proposition 4.1 and Lemma 4.2 on pp. 6–7; (5.1), Lemmas 5.1–5.2 and the final summation on pp. 10–16.
