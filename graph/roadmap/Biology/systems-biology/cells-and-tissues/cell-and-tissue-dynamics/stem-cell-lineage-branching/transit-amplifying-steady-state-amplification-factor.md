# Steady-state amplification factor of transit-amplifying lineages

In a hierarchical $(K + 1)$-compartment stem–progenitor lineage with critical stem self-renewal $m_{00} = 1$, finite steady-state mean compartment sizes exist if and only if every progenitor compartment is strictly subcritical ($m_{ii} < 1$ for $1 \le i \le K - 1$), giving an exact multiplicative amplification factor $\prod_{j=1}^K m_{j-1,j} / (1 - m_{jj})$.

**Setting.** Let $M$ be the upper-bidiagonal $(K + 1) \times (K + 1)$ mean matrix of a hierarchical stem–progenitor lineage with $K \ge 1$, $m_{00} = 1$, $m_{K,K} = 0$, $m_{i, i+1} > 0$ for $0 \le i \le K - 1$, and $m_{ii} \ge 0$ for $1 \le i \le K - 1$. Consider the expected-count recurrence $N_{n+1} = N_n M$ started from a homeostatic stem-cell pool $N_{0,0} = N_0 > 0$ (which remains constant: $N_{n,0} = N_0$ for all $n \ge 0$).

**Theorem (Subcritical progenitor homeostasis and amplification).**

1. **Spectral radius:** Because $M$ is upper triangular, its eigenvalues are its diagonal entries $\{1, m_{11}, \dots, m_{K-1, K-1}, 0\}$, so $\rho(M) = 1$ if and only if $\max_{1 \le i \le K - 1} m_{ii} \le 1$.
2. **Convergence to a finite steady state:** The progenitor submatrix $M_{\mathrm{prog}} = (m_{ij})_{1 \le i, j \le K}$ satisfies $\rho(M_{\mathrm{prog}}) < 1$ (making $I - M_{\mathrm{prog}}$ invertible with nonnegative Neumann series $(I - M_{\mathrm{prog}})^{-1} = \sum_{t=0}^\infty M_{\mathrm{prog}}^t$) if and only if $m_{ii} < 1$ for every $i \in \{1, \dots, K - 1\}$.
3. **Exact amplification factor:** Whenever $m_{ii} < 1$ for all $1 \le i \le K - 1$, the expected lineage counts $N_n$ converge as $n \to \infty$ to the unique finite steady-state profile

$$N_i^* = N_0 \prod_{j=1}^i \frac{m_{j-1, j}}{1 - m_{jj}} \qquad (i = 1, \dots, K).$$

Conversely, if $m_{ii} \ge 1$ for any progenitor stage $i \in \{1, \dots, K - 1\}$, then $N_{n, i} \to \infty$ as $n \to \infty$ (unbounded progenitor accumulation).

## Depends on

- [Multitype hierarchical stem–progenitor lineage branching model](multitype-hierarchical-stem-progenitor-branching-model.md)
- [Mean identity for multitype Galton–Watson processes](../../../../../Probability/branching-processes/galton-watson-process/multitype-galton-watson-processes.md)

## Proof depends on

- [Multitype hierarchical stem–progenitor lineage branching model](multitype-hierarchical-stem-progenitor-branching-model.md)
- [Mean identity for multitype Galton–Watson processes](../../../../../Probability/branching-processes/galton-watson-process/multitype-galton-watson-processes.md)

## Sources

- M. Kimmel and D. E. Axelrod, *Branching Processes in Biology*, 2nd ed., Springer (2015), Ch. 4 (multitype Galton–Watson cell-lineage hierarchies). <https://doi.org/10.1007/978-1-4939-1559-0>
- A. Marciniak-Czochra, T. Stiehl, A. D. Ho, W. Jäger, and W. Wagner, "Modeling of Asymmetric Cell Division in Hematopoietic Stem Cells—Regulation of Self-Renewal Is Essential for Efficient Repopulation", *Stem Cells and Development* 18(3) (2009), 377–386 (continuous-time ODE compartment-hierarchy context). <https://doi.org/10.1089/scd.2008.0143>
