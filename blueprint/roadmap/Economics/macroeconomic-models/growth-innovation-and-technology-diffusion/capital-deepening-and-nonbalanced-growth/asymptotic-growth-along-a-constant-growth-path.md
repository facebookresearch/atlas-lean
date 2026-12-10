# Asymptotic growth along a constant growth path

Assume Assumptions 1 and 2, and consider a solution of the [normalized dynamics of the two-sector economy](normalized-dynamics-of-the-two-sector-economy.md)
along which $\dot c/c$ is constant, a *constant growth path*, with $\kappa(0) \in (0, 1)$. Write $\omega = m_2 - (\alpha_2/\alpha_1)m_1$.

1. The capital share $\kappa$ solves the autonomous equation

    $$\frac{\dot\kappa}{\kappa} = G(\kappa)\,\alpha_1\alpha_2(1 - \varepsilon)\Bigl(\frac{m_2}{\alpha_2} - \frac{m_1}{\alpha_1}\Bigr),\qquad G(\kappa) = \frac{[\Delta\kappa + 1 - \alpha_1](1 - \kappa)}{\Delta\kappa + \alpha_2(1 - \alpha_1)} .$$

    It is strictly increasing and $\kappa(t) \to 1$, hence $\lambda(t) \to 1$.

2. The page assumes that $\chi(t) \to \chi^* \in (0, \infty)$ and $\dot\chi/\chi \to 0$. Then $c(t) \to c^*$, $\dot c/c = 0$, and

    $$\chi^* = \Bigl[\frac{\theta m_1/\alpha_1 + \rho + \delta}{\gamma^{\varepsilon/(\varepsilon-1)}(1 - \alpha_1)}\Bigr]^{-1/\alpha_1},\qquad c^* = \gamma^{\varepsilon/(\varepsilon-1)}(\chi^*)^{1-\alpha_1} - \chi^*\Bigl(\delta + n + \frac{m_1}{\alpha_1}\Bigr).$$

    The asymptotic growth rates of output, capital and labour are

    $$g^* = g_1^* = z^* = z_1^* = n + \frac{m_1}{\alpha_1},\qquad z_2^* = g^* - (1 - \varepsilon)\omega,\qquad g_2^* = g^* + \varepsilon\omega,\qquad n_1^* = n,\ n_2^* = n - (1 - \varepsilon)\omega .$$

    The capital share of income tends to $1 - \alpha_1$, and the interest rate to

    $$(1 - \alpha_1)\gamma^{\varepsilon/(\varepsilon-1)}(\chi^*)^{-\alpha_1} - \delta .$$

3. If moreover $\rho - n > (1 - \theta)m_1/\alpha_1$ (the page assumes this strict inequality; the source's Assumption 3 is the weak one), the transversality condition holds and $c^* > 0$.

4. A constant growth path exists and is unique.

The source states these results as its Theorem 1, under its Assumption 3 with a weak inequality; the hypotheses this page adds are marked in parts 2 and 3.

## Depends on

- [Normalized dynamics of the two-sector economy](normalized-dynamics-of-the-two-sector-economy.md)
- [Factor prices and the capital share in the static equilibrium](factor-prices-and-the-capital-share-in-the-static-equilibrium.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and V. Guerrieri, "Capital deepening and nonbalanced economic growth", *Journal of Political Economy* 116(3):467–498, 2008, <https://doi.org/10.1086/589523>, Section II.D, Assumption 3, Theorem 1 with its proof, equations (30)–(37) (printed pp.480–484).
