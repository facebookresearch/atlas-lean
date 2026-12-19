# Minimal polynomial degree and module generators

Let $A$ be a commutative ring with identity and $B$ an associative unital $A$-algebra that is finitely generated as an $A$-module, and write $g_A(B)$ for the least size of a set that spans $B$ as an $A$-module. Every $x\in B$ is annihilated by a monic polynomial in $A[T]$, and the least natural degree of such a polynomial is at most $g_A(B)$. If $B$ is moreover free as an $A$-module, that least degree is also at most $\operatorname{finrank}_A(B)$.

## Idea

Multiplication by $x$ is an $A$-linear endomorphism of $B$. The determinant trick, applied to it and to a spanning set of $g_A(B)$ elements, gives a monic polynomial $p$ of degree $g_A(B)$ that kills this endomorphism; applying $p$ of the endomorphism to $1$ gives $p(x)=0$. Over a nonzero base ring a basis of a finite free module spans it, which gives the rank bound; over the zero ring that bound holds trivially.

## Statements

- [The least number of module generators bounds the minimal-polynomial degree](minimum-generators.md)
- [The rank bound for a finite free algebra](finite-free-rank.md), the bound read from the rank when $B$ is free.

## Related results

- [Finitely generated module](../../../../RingTheory/modules/finitely-generated-module.md)
- [The determinant trick for a chosen family of generators](../../../../RingTheory/modules/nakayama-and-finite-modules/matrix-on-generators.md)
