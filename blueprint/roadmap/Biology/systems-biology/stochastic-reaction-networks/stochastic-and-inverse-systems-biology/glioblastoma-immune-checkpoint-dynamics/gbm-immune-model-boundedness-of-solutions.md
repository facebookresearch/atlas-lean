# GBM–immune model: boundedness of solutions

This page concerns the glioblastoma (GBM)–immune model. This model is a system of three ordinary differential equations for glioma cells, activated T cells and MDSCs. The page answers one question: can solutions that start with positive cell counts grow without limit, and what bound holds for the glioma cell count?

Let $C(t)$, $T(t)$, $M(t)$ be the numbers of glioma cells, activated T cells and MDSCs (myeloid-derived suppressor cells), with all parameters positive:

$$\frac{dC}{dt} = \lambda_C C\Big(1 - \frac{C}{C_{\max}}\Big) - \eta T C,$$

$$\frac{dT}{dt} = \frac{a_T + s_T T C}{1 + \rho T(T + \varepsilon_C C)} - r T M - d_T T,$$

$$\frac{dM}{dt} = s_M C + \frac{\alpha C}{q + C} - d_M M.$$

Here $\lambda_C$ and $C_{\max}$ are the tumor growth rate and carrying capacity, $\eta$ the kill rate of tumor cells by T cells, $a_T$ the T-cell activation rate, $s_T$ tumor-stimulated T-cell recruitment, $\rho$ the inhibition of T cells by PD-L1–PD-1 complexes, $\varepsilon_C$ the expression of PD-L1 on tumor cells relative to T cells, $r$ the suppression of T cells by MDSCs, $d_T$, $d_M$ the death rates of T cells and MDSCs, $s_M$ chemokine-driven (CCL2/CCL7) MDSC recruitment, and $\alpha$, $q$ the rate and steepness coefficient of MDSC expansion. $C(0)$ is the number of glioma cells at the initial time $t = 0$.

**Theorem.** Solutions starting with $C, T, M > 0$ stay bounded; in particular $C(t) \le \max\{C(0), C_{\max}\}$.

## Depends on

None.

## Proof depends on

- [Explicit solution of the logistic equation](../../../../population-dynamics/logistic-growth-equation/logistic.md)
- [GBM–immune model: positivity of solutions](gbm-immune-model-positivity-of-solutions.md)

## Sources

- H. G. Anderson, G. P. Takacs, D. C. Harris, Y. Kuang, J. K. Harrison and T. L. Stepien, "Global stability and parameter analysis reinforce therapeutic targets of PD-L1-PD-1 and MDSCs for glioblastoma", Journal of Mathematical Biology 88 (2024), article 10, <https://doi.org/10.1007/s00285-023-02027-y> (PMC10724342), Theorem 2.
