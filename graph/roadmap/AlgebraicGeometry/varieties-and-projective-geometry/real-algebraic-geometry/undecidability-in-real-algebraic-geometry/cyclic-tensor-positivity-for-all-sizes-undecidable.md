# Entrywise nonnegativity of cyclic tensors for all sizes is undecidable

Fix integers $m,D\ge7$. The following decision problem is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). The input consists of vectors $T_{\alpha,\beta}\in\mathbb Z^m$ for $1\le\alpha,\beta\le D$. Let $T_n$ be their [cyclic tensor family](cyclic-tensor-family.md). Decide whether

$$
(T_n)_{j_0,\ldots,j_n}\ge0
\quad\text{for every integer }n\ge0\text{ and all }1\le j_0,\ldots,j_n\le m.
$$

Here the entries are coordinates in the tensor product of the standard bases. The quantifier includes $n=0$, and zero local vectors are allowed.

## Depends on

- [Cyclic tensor family from local integer vectors](cyclic-tensor-family.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Positivity of a translation-invariant MPDO for all system sizes is undecidable](../../../../QuantumInformation/quantum-states-distances-and-entropy/tensor-network-states/positivity-of-translation-invariant-mpdos.md)
- [Periodic diagonal matrix product density operators](../../../../QuantumInformation/quantum-states-distances-and-entropy/tensor-network-states/periodic-diagonal-matrix-product-density-operators.md)
- [Positivity of a periodic diagonal matrix product density operator](../../../../QuantumInformation/quantum-states-distances-and-entropy/tensor-network-states/periodic-diagonal-mpdo-pos-semidef-iff.md)

## Expansion

- Prove that setting $(A_j)_{\alpha,\beta} = (T_{\alpha,\beta})_j$ yields $(T_n)_{j_0,\ldots,j_n} = \operatorname{tr}(A_{j_0}\cdots A_{j_n})$ for every $n \ge 0$ and all $1 \le j_0,\ldots,j_n \le m$ (used without proof in De las Cuevas, Klingler and Netzer, 2024, Section 6, p. 37, Theorem 52).
- Prove that positivity of periodic diagonal MPDOs with $m = D = 7$ is undecidable (used without proof in De las Cuevas, Klingler and Netzer, 2024, Section 6, p. 37, Theorem 52, citing De las Cuevas, Cubitt, Cirac, Wolf and Pérez-García, *Fundamental limitations in the purifications of tensor networks*, 2016, Section 3, Theorem 6).
- Prove that padding by zero matrices and zero rows and columns extends undecidability of periodic diagonal MPDO positivity from $m = D = 7$ to every fixed $m, D \ge 7$ (stated without proof in De las Cuevas, Klingler and Netzer, 2024, Section 6, p. 37, Theorem 52).

## Sources

- G. De las Cuevas, A. Klingler and T. Netzer, "Polynomial decompositions with invariance and positivity inspired by tensors", *Linear Algebra and its Applications* 698 (2024), 537–588, doi:[10.1016/j.laa.2024.05.025](https://doi.org/10.1016/j.laa.2024.05.025); numbering of [arXiv:2109.06680v2](https://arxiv.org/abs/2109.06680v2), Section 6, p. 37, Theorem 52 (citing De las Cuevas, Cubitt, Cirac, Wolf and Pérez-García 2016).
- G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García, "Fundamental limitations in the purifications of tensor networks", *Journal of Mathematical Physics* 57 (2016), 071902, doi:[10.1063/1.4954983](https://doi.org/10.1063/1.4954983), Section 3, Theorem 6.
