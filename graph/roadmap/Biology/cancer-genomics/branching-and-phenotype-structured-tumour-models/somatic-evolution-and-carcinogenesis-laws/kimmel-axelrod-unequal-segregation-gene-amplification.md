# Kimmel-Axelrod theorem on gene amplification by unequal segregation in branching processes

In branching-process models of gene amplification with random unequal segregation of gene copies, the fraction of amplified cells decays geometrically once selection is removed, and their copy-number distribution converges to a quasi-stationary law.

Consider a discrete-generation cell population in which every cell divides into two daughters. A cell carrying $j \ge 1$ copies of an amplified gene replicates them to $2j$ copies, which are segregated randomly between the daughters according to a symmetric law $P_j(i, 2j - i)$, $0 \le i \le 2j$, with $P_j(0, 2j) > 0$ for every $j$; cells with $0$ copies produce only $0$-copy daughters. Without selection all cells divide. Let $m_j$ be the mean number of daughters with at least one copy produced by a $j$-copy cell, and assume $\sup_j m_j < 2$ and the irreducibility conditions of the source on the amplified types.

**Theorem (Kimmel–Axelrod 1990).** Under the hypotheses above the expected numbers of amplified cells form a multitype process with spectral radius $\rho < 2$, so the expected fraction of amplified cells among all $2^n$ descendants after $n$ generations satisfies

$$
\mathbb{E}\left[ \text{fraction of cells with } j \ge 1 \text{ copies at generation } n \right] \le C\left( \frac{\rho}{2} \right)^n \to 0 ,
$$

and the conditional distribution of the copy number among amplified cells converges to a unique quasi-stationary distribution. This explains the gradual loss of drug resistance carried on unstable amplified genes after the drug is withdrawn.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Galton–Watson extinction criterion](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multitype branching process with unequal segregation of gene copies
2. Mean matrix of the amplified subpopulation and its spectral radius
3. Geometric decay of the amplified fraction and the quasi-stationary copy-number law

## Sources

- [M. Kimmel and D. E. Axelrod, *Mathematical models of gene amplification with applications to cellular drug resistance and tumorigenicity*, Genetics 125 (1990), 633-644](https://doi.org/10.1093/genetics/125.3.633)
