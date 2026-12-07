# GBM–immune tumor-free equilibrium: stability

This page concerns the glioblastoma (GBM)–immune model of glioma cells, activated T cells and MDSCs. It studies the linearization of the model at its tumor-free equilibrium. It asks when solutions near this equilibrium return to it, and when the equilibrium is a saddle instead.

Let $C(t)$, $T(t)$, $M(t)$ be the numbers of glioma cells, activated T cells and MDSCs (myeloid-derived suppressor cells), with all parameters positive:

$$\frac{dC}{dt} = \lambda_C C\Big(1 - \frac{C}{C_{\max}}\Big) - \eta T C,$$

$$\frac{dT}{dt} = \frac{a_T + s_T T C}{1 + \rho T(T + \varepsilon_C C)} - r T M - d_T T,$$

$$\frac{dM}{dt} = s_M C + \frac{\alpha C}{q + C} - d_M M.$$

Here $\lambda_C$ and $C_{\max}$ are the tumor growth rate and carrying capacity, $\eta$ the kill rate of tumor cells by T cells, $a_T$ the T-cell activation rate, $s_T$ tumor-stimulated T-cell recruitment, $\rho$ the inhibition of T cells by PD-L1–PD-1 complexes, $\varepsilon_C$ the expression of PD-L1 on tumor cells relative to T cells, $r$ the suppression of T cells by MDSCs, $d_T$, $d_M$ the death rates of T cells and MDSCs, $s_M$ chemokine-driven (CCL2/CCL7) MDSC recruitment, and $\alpha$, $q$ the rate and steepness coefficient of MDSC expansion.

$T_0^*$ is the unique positive root of $d_T\rho T^3 + d_T T - a_T = 0$, and $(0, T_0^*, 0)$ is the tumor-free equilibrium, that is, the constant solution with $C = 0$. The Jacobian is the matrix of partial derivatives of the three right-hand sides with respect to $(C, T, M)$. $\lambda_1$, $\lambda_2$, $\lambda_3$ denote its eigenvalues at $(0, T_0^*, 0)$. A saddle is an equilibrium whose Jacobian has some eigenvalues with positive real part and some with negative real part.

**Theorem.** The Jacobian at $(0, T_0^*, 0)$ has eigenvalues
$$\lambda_1 = \lambda_C - \eta T_0^*, \qquad \lambda_2 = -\frac{2a_T\rho T_0^*}{(1 + \rho T_0^{*2})^2} - d_T < 0, \qquad \lambda_3 = -d_M < 0.$$
Hence the tumor-free equilibrium is locally asymptotically stable if $\lambda_C < \eta T_0^*$ and a saddle if $\lambda_C > \eta T_0^*$.

## Depends on

- [GBM–immune tumor-free equilibrium: uniqueness](gbm-immune-tumor-free-equilibrium-uniqueness.md)

## Proof depends on

None.

## Expansion

At $C = 0$ the Jacobian is block triangular: the $C$ row has the single entry $\lambda_C - \eta T_0^*$, the $M$ row contributes $-d_M$, and $\lambda_2$ is the derivative of $a_T/(1 + \rho T^2) - d_T T$ at $T_0^*$.

## Sources

- H. G. Anderson, G. P. Takacs, D. C. Harris, Y. Kuang, J. K. Harrison and T. L. Stepien, "Global stability and parameter analysis reinforce therapeutic targets of PD-L1-PD-1 and MDSCs for glioblastoma", Journal of Mathematical Biology 88 (2024), article 10, <https://doi.org/10.1007/s00285-023-02027-y> (PMC10724342), Theorem 4.
