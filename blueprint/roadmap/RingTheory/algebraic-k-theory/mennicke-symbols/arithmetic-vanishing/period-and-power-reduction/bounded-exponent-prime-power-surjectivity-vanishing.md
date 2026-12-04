# Prime-part power surjectivity kills a bounded-exponent group

Let $H$ be a group and $M\ge1$ with $h^M=1$ for every $h$. If for each prime $p\mid M$ the map $h\mapsto h^{p^{v_p(M)}}$ is surjective, then $H$ is trivial.

## Proof sketch

For $x\in H$, choose $y$ with $x=y^{p^{v_p(M)}}$. Then $x^{M/p^{v_p(M)}}=y^M=1$. The finite order of $x$ therefore divides $M$ and each integer obtained by removing one full prime part of $M$. Their greatest common divisor is1, so $x=1$. If $M=1$, the exponent hypothesis already gives the conclusion.

## Depends on



## Proof depends on

- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Elementary group-order deduction in the unit-ideal case of Theorem3.6, printed pp.77–78.
