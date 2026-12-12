# Conservative compression optimization problem

Let $X \in [0, \infty)^{N \times N}$ be a liabilities matrix, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md). The *conservative compression optimization problem* is the linear program

$$
\min_{\tilde X \in \mathbb{R}^{N \times N}} \sum_{i, j} \tilde X_{ij} \quad \text{subject to} \quad \sum_j (\tilde X_{ji} - \tilde X_{ij}) = \sum_j (X_{ji} - X_{ij}) \ (i = 1, \dots, N), \qquad 0 \le \tilde X_{ij} \le X_{ij} \ (i, j = 1, \dots, N).
$$

The first constraint keeps every node's net position; the second makes the compression conservative, so that $\tilde X$ only lowers existing obligations and creates no new edges.

*The problem has a solution.* $\tilde X = X$ satisfies the constraints, so the feasible set is non-empty. It is closed and bounded, as an intersection of finitely many closed half-spaces and hyperplanes inside the box $\prod_{i, j} [0, X_{ij}]$, hence compact, and the linear objective attains its minimum on it.

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): liabilities matrices and net positions.

## Proof depends on

- The page states a definition and checks the existence of a solution directly.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 2, Definition 2.3 ((4)–(6)) and the existence remark after it.
