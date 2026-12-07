# Unique labor allocation with unit scale-trade elasticity

In the [multi-industry gravity model with industry-level economies of scale](multi-industry-gravity-model-with-scale-economies.md), fix an industry $k$ with $\alpha_k = 1$ and wages $w \in (0, \infty)^N$, and consider allocations $L_k \ne 0$, for which the trade shares are defined. Write $\varepsilon = \varepsilon_k$.

**Theorem.** If the $N \times N$ matrix $\bigl(\tau_{ni,k}^{-\varepsilon}\bigr)_{n,i}$ is nonsingular, the set $\mathcal L_k(w)$ of equilibrium labor allocations has exactly one element.


## Depends on

- [Multi-industry gravity model with industry-level economies of scale](multi-industry-gravity-model-with-scale-economies.md)

## Proof depends on

- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- K. Kucheryavyy, G. Lyn and A. Rodríguez-Clare, "Grounded by gravity: a well-behaved trade model with industry-level economies of scale", *American Economic Journal: Macroeconomics* 15(2):372–412, 2023, <https://doi.org/10.1257/mac.20190156>: Section III.A, Proposition 1, case (b) ($\alpha_k = 1$ with the matrix $\{\tau_{ni,k}^{-\varepsilon_k}\}$ nonsingular), and its proof in Appendix B (the potential (B5), Lemma 1 for $\alpha = 1$ and Lemma 3 with the problem (B6)). The page obtains the sign of the multiplier from the identity $\sum_ix_ig_i = \sum_ix_i - B$ in place of the source's "after some manipulations". (Read in the published version.)
- Not stated here: Proposition 1's remark that for $\alpha_k = 1$ the unique allocation may be interior or a corner allocation, and its case $\alpha_k > 1$.
