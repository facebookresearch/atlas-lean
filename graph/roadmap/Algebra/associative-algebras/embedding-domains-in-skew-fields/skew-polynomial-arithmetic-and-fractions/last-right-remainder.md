# The last nonzero right remainder generates the sum of the left ideals

Let $K$ be a field and $\sigma$ an automorphism of $K$. In $A=K[X;\sigma]$ the coefficients are on the left and $Xa=\sigma(a)X$ for $a\in K$.

For $f,g\in A$ not both zero, start with $r_0=f$ and $r_1=g$ and take successive right divisions

$$
r_{i-1}=q_i r_i+r_{i+1},\qquad r_{i+1}=0\ \text{or}\ \deg r_{i+1}<\deg r_i
$$

whenever $i\ge 1$ and $r_i\ne 0$. The process ends at a pair $(r_m,0)$ with $r_m\ne 0$ and

$$
Ar_m=Af+Ag.
$$

Here $Aa=\{wa:w\in A\}$ and $Af+Ag=\{uf+vg:u,v\in A\}$. The terminal index is $m=0$ if $g=0$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Remainders and left coefficient rows in extended right division](extended-right-division.md)

## Proof depends on

- [The coefficient rows track the two current remainders](left-row-tracking.md)
- [Right division in an Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md), part 2, with the quotient on the left

## Sources

- J. Gómez-Torrecillas, [*Basic Module Theory over Non-commutative Rings with Computational Aspects of Operator Algebras*](https://doi.org/10.1007/978-3-642-54479-8_2), Springer (2014), pp. 23–82. Locations in [arXiv:1312.7096v1](https://arxiv.org/pdf/1312.7096v1): §2.1.2, pp. 13–14, on the left ideal sum and extended Euclidean algorithm, and §2.4, (2.9) and Theorem 2, p. 20, for the nonzero row that generates the image when the input is a column.
