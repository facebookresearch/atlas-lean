# Prescribing the two traces in degree at least five

Let $q$ be any prime power and $n\ge5$. Except when $(q,n)=(2,6)$, for every ordered pair $(a,b)\in\mathbb F_q^2$ there exists a nonzero $\xi\in\mathbb F_{q^n}$ such that

$$\operatorname{Tr}_{\mathbb F_{q^n}/\mathbb F_q}(\xi)=a,\qquad \operatorname{Tr}_{\mathbb F_{q^n}/\mathbb F_q}(\xi^{-1})=b,\qquad \operatorname{ord}(\xi+\xi^{-1})=q^n-1.$$

The order is multiplicative: $\xi+\xi^{-1}$ must generate $\mathbb F_{q^n}^{\times}$. There is no requirement that $\xi$ generate this group. For the exceptional extension $\mathbb F_{64}/\mathbb F_2$, the pairs $(0,0)$ and $(1,1)$ have no such witness.

## Depends on

- [The exact character count for a primitive reciprocal sum](counting-witnesses.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [A finite subgroup of the units of an integral domain is cyclic](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)
- [An additive-character test for both prescribed traces](two-trace-indicator.md)
- [Primitive polynomials via primitive roots of unity](../iff-is-primitive-root.md)

## Proof depends on

- [A lower bound uniform in the two prescribed traces](uniform-lower-bound.md)
- [Combining counts for the missing prime divisors](prime-sieve-counts.md)
- [The exact character count for a primitive reciprocal sum](counting-witnesses.md)
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), for the multiplicative order checks on the reciprocal sum in the finite verification.

## Expansion

The uniform bound and the sieves are the starting point, not a proof of the complete range. The authors treat degrees at least six and degree five separately, then verify remaining fields and trace pairs in §6. A formal proof still needs the refined sieve estimates, the finite reductions and verified witnesses or exhaustions for the remaining cases.

## Sources

- A. R. Booker, S. D. Cohen, N. Leong and T. Trudgian, [*Primitive elements with prescribed traces*](https://arxiv.org/pdf/2112.10268v2), arXiv:2112.10268v2 (27 March 2022), §1, Theorem 1.1, p. 2; §§4–5 for the degree split; §6, p. 9, explicitly identifying the two failure pairs, and pp. 9–10 for the finite checks. Published in *Finite Fields and Their Applications* 84 (2022), 102094.
