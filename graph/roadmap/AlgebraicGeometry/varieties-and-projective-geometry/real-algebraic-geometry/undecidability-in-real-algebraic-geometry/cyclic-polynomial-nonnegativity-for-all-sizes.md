# Nonnegativity of a cyclically invariant polynomial for all system sizes is undecidable

No algorithm decides, given finitely many integer polynomials $p_{\alpha,\beta}$ that are combinations of squares of variables, whether the cyclically invariant polynomials $p_n$ they generate are nonnegative, or sums of squares, for every system size $n$; this holds already for each fixed $m \ge 7$ and $D \ge 7$.

**Setting (De las Cuevas, Klingler and Netzer).** Given positive integers $m$ and $D$ and polynomials $p_{\alpha,\beta} \in \mathbb{Z}[x_1, \dots, x_m]$ for $\alpha, \beta \in \{1, \dots, D\}$, let $\mathbf{x}^{[0]}, \dots, \mathbf{x}^{[n]}$ be $n + 1$ disjoint copies of the variables $\mathbf{x} = (x_1, \dots, x_m)$ and

$$
p_n = \sum_{\alpha_0, \dots, \alpha_n = 1}^{D} p_{\alpha_0, \alpha_1}(\mathbf{x}^{[0]})\, p_{\alpha_1, \alpha_2}(\mathbf{x}^{[1]}) \cdots p_{\alpha_n, \alpha_0}(\mathbf{x}^{[n]}) \in \mathbb{R}[\mathbf{x}^{[0]}, \dots, \mathbf{x}^{[n]}],
$$

a polynomial invariant under cyclic shifts of the copies. The input of the decision problem is $m$, $D$ and the family $(p_{\alpha,\beta})$.

**Theorem (De las Cuevas, Klingler and Netzer).** The following two problems are undecidable (Theorem 51 of arXiv:2109.06680v2):

1. is $p_n$ a sum of squares of polynomials for all $n \in \mathbb{N}$?
2. is $p_n$ nonnegative on all of $\mathbb{R}^{m(n+1)}$ for all $n \in \mathbb{N}$?

Both remain undecidable for each fixed $m \ge 7$ and $D \ge 7$ when every $p_{\alpha,\beta}$ has the form $\sum_{j=1}^m c_{\alpha,\beta,j} x_j^2$ with $c_{\alpha,\beta,j} \in \mathbb{Z}$.

The source notes that the bounded version of these questions, with $n$ fixed, is NP-hard.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Polynomial family from cyclic products of local polynomials](cyclic-polynomial-family.md)

## Proof depends on

- [Entrywise nonnegativity of cyclic tensors for all sizes is undecidable](cyclic-tensor-positivity-for-all-sizes-undecidable.md)
- [Tensor entrywise nonnegativity corresponds to polynomial positivity](tensor-polynomial-positivity-correspondence.md)

## Expansion

- Prove that with $p_{\alpha,\beta} = \sum_j (T_{\alpha,\beta})_j x_j^2$, the cyclic polynomial $p_n$ is the polynomial associated with the cyclic tensor $T_n$ (De las Cuevas, Klingler, and Netzer 2024, Section 6, Theorem 52).

## Sources

- G. De las Cuevas, A. Klingler and T. Netzer, "Polynomial decompositions with invariance and positivity inspired by tensors", *Linear Algebra and its Applications* 698:537–588, 2024, doi:[10.1016/j.laa.2024.05.025](https://doi.org/10.1016/j.laa.2024.05.025); read as arXiv:2109.06680v2 ([arXiv](https://arxiv.org/abs/2109.06680v2)), whose numbering is used: Problem 50, Theorem 51 with its proof and Theorem 52, in the section on an undecidable problem regarding unconstrained decompositions.
- G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García, "Fundamental limitations in the purifications of tensor networks", *Journal of Mathematical Physics* 57:071902, 2016, doi:[10.1063/1.4954983](https://doi.org/10.1063/1.4954983), the theorem reduced from; not read, cited beside the source above.
