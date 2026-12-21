# Remainders and left coefficient rows in extended right division

Let $K$ be a field and $\sigma$ an automorphism of $K$. In $A=K[X;\sigma]$ the coefficients are on the left and $Xa=\sigma(a)X$ for $a\in K$.

For $f,g\in A$ not both zero, start with the two rows

$$
(r_0,u_0,v_0)=(f,1,0),\qquad (r_1,u_1,v_1)=(g,0,1).
$$

For $i\ge 1$ with $r_i\ne 0$, take the right division $r_{i-1}=q_i r_i+r_{i+1}$ with $r_{i+1}=0$ or $\deg r_{i+1}<\deg r_i$. The coefficient update is

$$
(u_{i+1},v_{i+1})=(u_{i-1}-q_i u_i,\ v_{i-1}-q_i v_i).
$$

Stop at the first $r_{m+1}=0$ with $m\ge 0$. In particular, when $g=0$ take $m=0$. With $c$ the leading coefficient of the last nonzero remainder $r_m$, the monic output row is

$$
(c^{-1}r_m,\ c^{-1}u_m,\ c^{-1}v_m).
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Monic greatest common right divisor of skew polynomials](monic-common-right-divisor.md)
- [Right division in an Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md), part 2, with the quotient on the left

## Sources

- J. Gómez-Torrecillas, [*Basic Module Theory over Non-commutative Rings with Computational Aspects of Operator Algebras*](https://doi.org/10.1007/978-3-642-54479-8_2), Springer (2014), pp. 23–82. Locations in [arXiv:1312.7096v1](https://arxiv.org/pdf/1312.7096v1): §2.1.2, pp. 13–14, and §2.4, p. 20, the simultaneous elementary row operations on a matrix and the identity before Theorem 2. Here the matrix has one column and two rows.
- H. Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), Chapter 8 of [*Concise Encyclopedia of Coding Theory*](https://www.routledge.com/link/link/p/book/9781138551992), Chapman & Hall/CRC (2021). Locations in arXiv:1902.03516v2 (4 March 2019), §2: Definition 2.6 and Theorem 2.8(a)–(b), pp. 4–5. The name of the division here follows the side of the divisor, not the quotient.
