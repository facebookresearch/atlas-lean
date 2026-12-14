# Nonnegativity of a cyclically invariant polynomial for all system sizes is undecidable

The following decision problem is undecidable. The input consists of positive integers $m,D$ and polynomials $p_{\alpha,\beta}\in\mathbb Z[x_1,\ldots,x_m]$ for $1\le\alpha,\beta\le D$. Let $p_n$ be their polynomial family from cyclic products. Decide whether

$$
p_n(\mathbf a^{[0]},\ldots,\mathbf a^{[n]})\ge0
\quad\text{for every integer }n\ge0\text{ and every }(\mathbf a^{[0]},\ldots,\mathbf a^{[n]})\in(\mathbb R^m)^{n+1}.
$$

For every fixed pair of integers $m,D\ge7$, the problem remains undecidable when the input consists only of local polynomials of the form

$$
p_{\alpha,\beta}(\mathbf x)=\sum_{j=1}^{m}c_{\alpha,\beta,j}x_j^2,\qquad c_{\alpha,\beta,j}\in\mathbb Z,
$$

where $\mathbf x=(x_1,\ldots,x_m)$. Zero coefficients and zero local polynomials are allowed. The quantifier includes $n=0$. No algorithm terminates on every input and correctly decides the condition.

## Remarks

The source's claims beyond the statement above.

> We remark that Problem 50 remains undecidable if the input polynomials are in Q[x], since multiplying all polynomials by a positive constant does not change the positivity/sos property.

> It can also be shown that a bounded version of the questions of Problem 50—i.e. where n is fixed—result in an NP-hard problem [16].

De las Cuevas, Klingler and Netzer, Section 6, p. 38, remarks following the proof of Theorem 51.

## Depends on

- [Polynomial family from cyclic products of local polynomials](cyclic-polynomial-family.md)
- [Cyclic shifts preserve the polynomial family](cyclic-polynomial-invariance.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Entrywise nonnegativity of cyclic tensors for all sizes is undecidable](cyclic-tensor-positivity-for-all-sizes-undecidable.md)
- [Cyclic tensor families and their polynomial families correspond](cyclic-tensor-polynomial-correspondence.md)
- Section 6, p. 38, proof of Theorem 51: reduction using $p_{\alpha,\beta}(\mathbf x)=\sum_j(T_{\alpha,\beta})_j x_j^2$.

## Sources

- G. De las Cuevas, A. Klingler and T. Netzer, "Polynomial decompositions with invariance and positivity inspired by tensors", *Linear Algebra and its Applications* 698 (2024), 537–588, doi:[10.1016/j.laa.2024.05.025](https://doi.org/10.1016/j.laa.2024.05.025); numbering of [arXiv:2109.06680v2](https://arxiv.org/abs/2109.06680v2), Section 6, pp. 37–38, Problem 50(b), Theorem 51 and its proof.
