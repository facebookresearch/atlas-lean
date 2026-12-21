# Block rank in the multiplicative von Staudt construction

Let $F$ be a field, let $c\ge 1$ be an integer, and let $A,B,C$ be $c\times c$ matrices over $F$. With $I_c$ the identity matrix, the three block columns satisfy

$$
\operatorname{rank}\begin{pmatrix}
-I_c & 0 & C \\
A & -I_c & 0 \\
0 & B & -I_c
\end{pmatrix}
=2c+\operatorname{rank}(BAC-I_c).
$$

Thus the span of the three block columns has dimension $2c$ exactly when $BAC=I_c$. This is how a rank-two line in the triangle construction records a matrix product: if the first, second and third sides carry the labels $y,x,z$, respectively, the product tested is $T_xT_yT_z$, not $T_yT_xT_z$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

None.

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): Lemma 3.6(b) (block rank); §2, the block normal form following Figure 1, and the proof of Proposition 4.5, equation (1) (side order). (not read; unverified)
