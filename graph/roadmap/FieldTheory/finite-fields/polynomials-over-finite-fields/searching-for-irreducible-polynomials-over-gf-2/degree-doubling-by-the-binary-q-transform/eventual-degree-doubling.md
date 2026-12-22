# Reaching an indefinitely degree-doubling sequence

Let $f_0\in\mathbb F_2[X]$ be irreducible of degree $n=2^\ell m\ge1$ with $m$ odd. There exists a sequence of irreducible binary polynomials starting at $f_0$ and an index $0\le s\le\ell+3$ such that, for $0\le i<s$, $f_{i+1}$ is an irreducible factor of $f_i^Q$ (possibly $f_i^Q$ itself), $f_s$ is of type $(A,n)$ or $(A,2n)$, and for every $i\ge s$,

$$f_{i+1}=f_i^Q,\qquad \deg(f_{i+1})=2\deg(f_i).$$

Before $s$, an irreducible factor may have to be selected instead of retaining the whole transform. The result provides a suitable sequence; it does not assert that every initial choice of factors gives this tail.

## Depends on

- [The binary Q-transform](the-binary-transform.md)
- [Four types of binary irreducible polynomials](two-coefficient-types.md)
- [Monic irreducible binary polynomials exist in every degree](../exists-monic-irreducible-zmod-two.md), for the possible binary irreducible seeds.
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)

## Proof depends on

- [Q-transform transitions from the first three types](transitions-from-a-b-and-c.md)
- [A nonperiodic root among the type D factor pair](type-d-and-nonperiodicity.md)
- [A bounded passage from type D to type A](bounded-type-d-phase.md)
- [The linear coefficient test and the reciprocal-factor alternative](irreducibility-and-reciprocal-factors.md)

## Expansion

An A seed needs no preparatory steps. For B and C, use the indicated transitions before the bounded type D phase. For a D seed use an A factor immediately if available; otherwise one member of the reciprocal pair has a nonperiodic root. Section 3.2 allows trying the other factor if the first attempt fails to reach type A within the bound. Once type A is reached, take the entire transform at every step.

## Sources

- S. Ugolini, [*Sequences of binary irreducible polynomials*](https://arxiv.org/pdf/1204.6692v2), arXiv:1204.6692v2 (1 September 2012), §§3.1–3.2, especially Theorem 3.9 and the case analysis on pp. 5–6; the degree bound is also stated in §1, pp. 1–2. Published in *Discrete Mathematics* 313 (2013), 2656–2662.
