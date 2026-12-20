# A lower bound on a product of root distances selected by a graph

Let $P\in\mathbb C[X]$ have degree $d\ge1$, leading coefficient $a_d$, and distinct roots $v_1,\ldots,v_r$ with respective multiplicities $m_1,\ldots,m_r$. Its multiplicative Mahler measure is

$$
M(P)=|a_d|\prod_{j=1}^r\max\{1,|v_j|\}^{m_j}.
$$

Use the subdiscriminant normalization of Escorcielo and Perrucci, equation (1):

$$
|\operatorname{sDisc}_{d-r}(P)|^{1/2}=|a_d|^{r-1}\left(\prod_{j=1}^r m_j\right)^{1/2}\prod_{1\le i<j\le r}|v_i-v_j|.
$$

Choose any subset of the distinct roots as vertices of a simple undirected graph, and write $E$ for its set of edges. Then

$$
\prod_{\{u,v\}\in E}|u-v|\ \ge\ |\operatorname{sDisc}_{d-r}(P)|^{1/2} M(P)^{-(r-1)}\left(\frac{r}{\sqrt3}\right)^{-|E|}r^{-r/2}\,3^{-\min\{d,2d-2r\}/6}.
$$

Each edge contributes once. The root products defining the two quantities on the right use the whole polynomial, not just the selected vertices. Empty products are one.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb C$, and [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md), for $d=\sum_j m_j$.
- [Logarithmic Mahler measure](../../../../NumberTheory/heights-mahler-measure/multivariable-mahler-measure/logarithmic-mahler-measure.md), in one variable: $M(P)$ is the multiplicative measure, not its logarithm.
- Escorcielo–Perrucci, v1, p. 2 and (1) on p. 4: edges join different roots with no repeated edge; the subdiscriminant uses the multiplicities as well as the distances among all distinct roots.

## Proof depends on

- Escorcielo–Perrucci, Definition 4 and Lemmas 5–6, pp. 2–3, for the complex divided differences used in the Vandermonde row replacements. The proof, (2)–(3) on p. 4, extracts one root difference from the determinant for each edge.
- [Hadamard's determinant inequality](../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/hadamard-s-determinant-inequality/hadamard-determinant-inequality.md), applied to the new rows, with Lemma 7 on their norm estimates and Lemma 8 on the product of the multiplicities (pp. 3–5).

## Expansion

Distinguish the total degree from the number of distinct roots. An orientation used in the determinant proof is not a hypothesis on the graph.

## Sources

- Paula Escorcielo and Daniel Perrucci, [*On the Davenport–Mahler bound*](https://doi.org/10.1016/j.jco.2016.12.001), *Journal of Complexity* **41** (2017), 72–81. Locators refer to [arXiv:1606.06572v1](https://arxiv.org/abs/1606.06572v1): Theorem 3, p. 2; proof, pp. 3–5, including the subdiscriminant normalization (1), p. 4.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [multiplicative Mahler measure as a product over roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L226) and the [Vandermonde determinant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L220).
