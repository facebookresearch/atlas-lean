# PTAS for Maximum Independent Set of Axis-Parallel Rectangles

Does there exist a polynomial-time approximation scheme for the maximum independent set of axis-parallel rectangles in the plane? Polynomial-time $(2+\varepsilon)$-approximations and a quasi-polynomial-time approximation scheme are known, but no polynomial-time $(1+\varepsilon)$-approximation for every $\varepsilon>0$.

An instance is a finite family $\mathcal{R}=\{r_1,\dots,r_n\}$ of open axis-parallel rectangles $r_i=(a_i,b_i)\times(c_i,d_i)\subseteq\mathbb{R}^2$ with rational coordinates, $a_i<b_i$ and $c_i<d_i$. A subfamily is independent if its rectangles are pairwise disjoint, and $\mathrm{OPT}$ is the largest size of an independent subfamily. The question: for every rational $\varepsilon>0$, is there an algorithm that runs in time polynomial in $n$ and the coordinate encoding length (with a degree that may depend on $\varepsilon$) and outputs an independent subfamily of size at least

$$
\frac{\mathrm{OPT}}{1+\varepsilon}?
$$

The question concerns the unweighted problem; the weighted version, which maximizes total weight, is a harder variant of the same question. Because the problem is strongly NP-hard, a fully polynomial-time scheme is ruled out unless P equals NP, so a PTAS is the strongest possible positive answer.

## What would settle it

A polynomial-time $(1+\varepsilon)$-approximation for every fixed $\varepsilon>0$ would answer the question positively. A proof that for some $\varepsilon_0>0$ no polynomial-time $(1+\varepsilon_0)$-approximation exists unless P equals NP (APX-hardness) would answer it negatively; given the quasi-polynomial-time scheme, that would place an NP-hard problem in quasi-polynomial time.

## Status

As of 2026-12-12, Adamaszek and Wiese, and Gálvez, Khan, Mari, Mömke, Pittu and Wiese, leave the existence of a PTAS open in the versions cited; this page does not certify its present status. Adamaszek and Wiese give a quasi-polynomial-time approximation scheme, which makes APX-hardness unlikely. Mitchell gives the first polynomial-time constant-factor approximation, with ratio $10$, and Gálvez et al. improve the ratio to $2+\varepsilon$ by recursive partitions into constant-complexity polygons. For axis-parallel squares and other fat objects, PTASs are known. The input rectangles follow the format of [this page](../../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/graph-class-recognition-and-order-dimension/rect.md); the [VC dimension of axis-parallel rectangles](../../../computational-geometry/epsilon-nets-and-epsilon-samples/vc-dimension-of-axis-parallel-rectangles.md) is $4$.

## Depends on

- [Axis-parallel rectangles](../../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/graph-class-recognition-and-order-dimension/rect.md)

## Proof depends on

None.

## Sources

- A. Adamaszek and A. Wiese, "Approximation schemes for maximum weight independent set of rectangles", Proceedings of the 54th IEEE Symposium on Foundations of Computer Science (FOCS 2013); arXiv:1307.1774v1, [https://arxiv.org/abs/1307.1774v1](https://arxiv.org/abs/1307.1774v1).
- J. S. B. Mitchell, "Approximating maximum independent set for rectangles in the plane", Proceedings of the 62nd IEEE Symposium on Foundations of Computer Science (FOCS 2021); arXiv:2101.00326v3, [https://arxiv.org/abs/2101.00326v3](https://arxiv.org/abs/2101.00326v3).
- W. Gálvez, A. Khan, M. Mari, T. Mömke, M. R. Pittu and A. Wiese, "A $(2+\varepsilon)$-approximation algorithm for maximum independent set of rectangles", journal version (2026), [https://doi.org/10.1145/3820880](https://doi.org/10.1145/3820880), abstract.
