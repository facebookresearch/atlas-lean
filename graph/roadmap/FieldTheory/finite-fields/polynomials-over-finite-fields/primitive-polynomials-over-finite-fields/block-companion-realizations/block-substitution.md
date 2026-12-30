# Block substitution in the companion matrix of a minimal polynomial

Let $q$ be a prime power and $m,n\ge 1$ integers. Fix fields $F=\mathbb F_q\subseteq K=\mathbb F_{q^m}\subseteq E=\mathbb F_{q^{mn}}$. Let $f\in F[X]$ be monic and irreducible of degree $mn$, and let $\alpha\in E$ be a root of $f$. The minimal polynomial $g$ of $\alpha$ over $K$ has degree $n$. Write

$$
g(X)=X^n-\sum_{i=0}^{n-1}\beta_i X^i,\qquad \beta_i\in K.
$$

Fix any ordered $F$-basis of $K$. For $c\in K$, let $A(c)$ be the $m\times m$ matrix of $x\mapsto cx$ on $K$ in this basis, acting on coordinate columns. In the scalar companion matrix of $g$, replace each entry $c$ by $A(c)$. Explicitly, the resulting $mn\times mn$ matrix $T$ has last block column $A(\beta_0),\ldots,A(\beta_{n-1})$ from top to bottom. In each block column $1\le j<n$, the only nonzero block is the identity $I_m$ in row $j+1$. For $n=1$ this gives $T=A(\beta_0)$.

Then $f(T)=0$ and the characteristic polynomial of $T$ over $F$ is

$$
\det(XI_{mn}-T)=f(X).
$$

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Minimal polynomial of an algebraic element](../../../../extensions-and-closure/algebraic-extensions-and-degree/minimal-polynomial.md)
- [Faithful matrix representation in right-basis coordinates](../../../../../LinearAlgebra/bases-and-dimension/division-ring-scalar-change/regular-representation-with-basis.md), for matrices over $K$ written in coordinates over $F$.
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md), for the characteristic polynomial as a formal determinant.

## Proof depends on

- [Field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md), §1, for the degree of a simple extension in terms of the minimal polynomial.
- [Tower law for degrees of field extensions](../../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Entry of a right-basis regular matrix](../../../../../LinearAlgebra/bases-and-dimension/division-ring-scalar-change/regular-representation-with-basis-apply.md), for the multiplication blocks of the matrix representation.
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md), applied to the scalar companion matrix over $K$.
- [Divisibility for finite square matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/the-minimal-polynomial-divides-the-characteristi/divisibility-for-finite-square-matrices.md), for the minimal polynomial of $T$ over $F$.

## Expansion

Identify the characteristic polynomial of the scalar companion matrix with $g$ and show that evaluation of polynomials in $F[X]$ commutes with the block substitution in (4).

## Sources

- Sudhir R. Ghorpade and Samrith Ram, [*Block companion Singer cycles, primitive recursive vector sequences, and coprime polynomial pairs over finite fields*](https://arxiv.org/pdf/1102.5335v1), *Finite Fields and Their Applications* **17** (2011), no. 5, 461–472. In arXiv:1102.5335v1, see (1), p. 1, and the proof of Proposition 2.2, §2, pp. 3–4, especially (4) and the two companion matrices on p. 3.
