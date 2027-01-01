# Relative traces map normal elements onto normal generators of the intermediate fields

Let $q$ be a prime power, let $m\ge1$, and for a positive divisor $u$ of $m$ let $K_u=\mathbb F_{q^u}\subseteq K_m$. Let $L_f$ be the [action of a polynomial](normal-elements-as-units-modulo-x-pow-m-minus-one.md) $f\in\mathbb F_q[X]$ on $K_m$ through the $q$-th power map. For a positive divisor $d$ of $m$ let

$$
T=\frac{X^m-1}{X^d-1}=\sum_{r=0}^{m/d-1}X^{dr}\in\mathbb F_q[X].
$$

1. $\operatorname{Tr}_{m/d}(z)=\sum_{r=0}^{m/d-1}z^{q^{dr}}=L_T(z)$ for $z\in K_m$. So $\operatorname{Tr}_{m/d}(L_f(z))=L_f(\operatorname{Tr}_{m/d}(z))$ for all $f\in\mathbb F_q[X]$.
2. $\operatorname{Tr}_{m/d}$ maps $K_m$ onto $K_d$.
3. If $z\in K_m$ is normal over $\mathbb F_q$, then $\operatorname{Tr}_{m/d}(z)\in K_d$ is normal over $\mathbb F_q$.
4. If $e$ is a positive divisor of $d$, then $\operatorname{Tr}_{d/e}\circ\operatorname{Tr}_{m/d}=\operatorname{Tr}_{m/e}$.
5. Every element of $K_d$ that is normal over $\mathbb F_q$ is $\operatorname{Tr}_{m/d}(z)$ for some $z\in K_m$ that is normal over $\mathbb F_q$.

## Depends on

- [Normal elements of a finite field correspond to units modulo $X^m-1$](normal-elements-as-units-modulo-x-pow-m-minus-one.md)
- [The subfields of $\mathbb F_{p^n}$ correspond to the divisors of $n$](../subfields-correspond-to-divisors.md)
- [Trace as a sum of Frobenius powers](../trace-as-a-sum-of-frobenius-powers/summing-the-frobenius-iterates-of-a-field-elemen.md)

## Proof depends on

- [Normal elements of a finite field correspond to units modulo $X^m-1$](normal-elements-as-units-modulo-x-pow-m-minus-one.md)
- [Normal basis theorem](../../../galois-theory/finite-galois-extensions/normal-basis-theorem.md), for a normal element of $K_m$ in items 2 and 5
- [Units modulo a divisor lift to units in a principal ideal domain](../../../../RingTheory/commutative-rings/congruences-and-the-chinese-remainder-theorem/units-modulo-a-divisor-lift-to-units.md), for item 5
- [Trace in a tower](../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/trace-in-a-tower.md), for item 4

## Expansion

The proof of item 2 writes $K_d$ as the kernel of $L_{X^d-1}$ on $K_m$. Item 5 lifts a unit modulo $X^d-1$ to a unit modulo $X^m-1$. A source check compares item 3 with the lemma cited below.

## Sources

- Arpan Chandra Mazumder, Giorgos Kapetanakis and Dhiren Kumar Basnet, *Normal and primitive normal elements with prescribed traces in intermediate extensions of finite fields*, Finite Fields and Their Applications **110** (2026), article 102745, DOI `10.1016/j.ffa.2025.102745`; in [arXiv:2510.14840v1](https://arxiv.org/abs/2510.14840v1), Lemma 3.1, p. 5, for item 3, as background.

The proofs are derived here.
