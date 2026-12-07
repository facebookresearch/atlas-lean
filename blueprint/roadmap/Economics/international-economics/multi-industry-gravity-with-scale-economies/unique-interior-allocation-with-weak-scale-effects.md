# Unique interior labor allocation when scale effects are weak

In the [multi-industry gravity model with industry-level economies of scale](multi-industry-gravity-model-with-scale-economies.md), fix an industry $k$ and wages $w \in (0, \infty)^N$, and consider allocations $L_k \ne 0$, for which the trade shares are defined. Write $\alpha = \alpha_k$, $\varepsilon = \varepsilon_k$, and use the convention $0^0 = 1$ when $\alpha = 0$.

**Theorem.** If $0 \le \alpha < 1$, the set $\mathcal L_k(w)$ of equilibrium labor allocations has exactly one element, and it is interior.


## Depends on

- [Multi-industry gravity model with industry-level economies of scale](multi-industry-gravity-model-with-scale-economies.md)

## Proof depends on

- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- K. Kucheryavyy, G. Lyn and A. Rodríguez-Clare, "Grounded by gravity: a well-behaved trade model with industry-level economies of scale", *American Economic Journal: Macroeconomics* 15(2):372–412, 2023, <https://doi.org/10.1257/mac.20190156>: Section III.A, Proposition 1 (the case $0 \le \alpha_k < 1$), and its proof in Appendix B (the change of variables $x_i = w_iL_{i,k}$, the potential (B5) and Lemmas 1–3). The page shows uniqueness through the unconstrained critical points of the strictly convex potential instead of the source's constrained first-order conditions (B7)–(B8), and obtains $c = 0$ from the identity $\sum_ix_ig_i = \sum_ix_i - B$. (Read in the published version.)
- The cases $\alpha_k = 1$ (with the non-singularity condition on trade costs) and $\alpha_k > 1$ of Proposition 1 are not stated here.
