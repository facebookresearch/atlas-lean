# Q-transform transitions from the first three types

For binary irreducible inputs the two coefficient positions govern the following transitions.

- From $(A,n)$ the whole transform is an irreducible of type $(A,2n)$. Thus this type persists under repeated Q-transformation.
- From $(B,n)$ with $n>1$ the whole transform has type $(D,2n)$. The exceptional $(B,1)$ input is $X$: its transform is $(X+1)^2$, and the irreducible factor $X+1$ has type $(A,1)$.
- From $(C,n)$ the transform splits into two distinct reciprocal irreducibles of degree $n$. One has type $(B,n)$ and the other $(C,n)$. Choosing the type B factor gives a type D polynomial of degree $2n$ on the next transformation.

## Depends on

- [The binary Q-transform](the-binary-transform.md)
- [Four types of binary irreducible polynomials](two-coefficient-types.md)
- [The linear coefficient test and the reciprocal-factor alternative](irreducibility-and-reciprocal-factors.md)

## Proof depends on

- [The linear coefficient test and the reciprocal-factor alternative](irreducibility-and-reciprocal-factors.md)
- [Coefficients next to the ends of a binary Q-transform](neighboring-coefficients.md)
- [Four types of binary irreducible polynomials](two-coefficient-types.md)

## Expansion

Use the linear coefficient to decide irreducibility, then the subleading coefficient to identify the two new outer coefficients. For type C, the sum shows only that one reciprocal factor has type B and the other type C. Choose the type B factor by its linear coefficient $1$ (its subleading coefficient is $0$). Evaluate the degree-one type B seed directly rather than invoking the higher-degree factor alternative.

## Sources

- The type A assertion is Meyn’s result recalled in S. Ugolini, [*Sequences of binary irreducible polynomials*](https://arxiv.org/pdf/1204.6692v2), arXiv:1204.6692v2 (1 September 2012), §1, Theorem 1.2 and its iteration, pp. 1–2. The type B and C assertions are Theorems 3.5–3.6 and Remark 3.7, p. 4. Published in *Discrete Mathematics* 313 (2013), 2656–2662.
