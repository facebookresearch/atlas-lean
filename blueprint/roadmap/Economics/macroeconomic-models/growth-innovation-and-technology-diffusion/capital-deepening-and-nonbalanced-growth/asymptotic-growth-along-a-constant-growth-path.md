# Asymptotic growth along a constant growth path

Assume Assumptions 1 and 2, and consider a solution of the [normalized dynamics of the two-sector economy](normalized-dynamics-of-the-two-sector-economy.md)
along which $\dot c/c$ is constant, a *constant growth path*, with $\kappa(0) \in (0, 1)$. Write $\omega = m_2 - (\alpha_2/\alpha_1)m_1$.

1. The capital share $\kappa$ solves the autonomous equation

    $$\frac{\dot\kappa}{\kappa} = G(\kappa)\,\alpha_1\alpha_2(1 - \varepsilon)\Bigl(\frac{m_2}{\alpha_2} - \frac{m_1}{\alpha_1}\Bigr),\qquad G(\kappa) = \frac{[\Delta\kappa + 1 - \alpha_1](1 - \kappa)}{\Delta\kappa + \alpha_2(1 - \alpha_1)} .$$

    It is strictly increasing and $\kappa(t) \to 1$, hence $\lambda(t) \to 1$.

2. Suppose also that $\chi(t) \to \chi^* \in (0, \infty)$ and $\dot\chi/\chi \to 0$. Then $c(t) \to c^*$, $\dot c/c = 0$, and

    $$\chi^* = \Bigl[\frac{\theta m_1/\alpha_1 + \rho + \delta}{\gamma^{\varepsilon/(\varepsilon-1)}(1 - \alpha_1)}\Bigr]^{-1/\alpha_1},\qquad c^* = \gamma^{\varepsilon/(\varepsilon-1)}(\chi^*)^{1-\alpha_1} - \chi^*\Bigl(\delta + n + \frac{m_1}{\alpha_1}\Bigr).$$

    The asymptotic growth rates of output, capital and labour are

    $$g^* = g_1^* = z^* = z_1^* = n + \frac{m_1}{\alpha_1},\qquad z_2^* = g^* - (1 - \varepsilon)\omega,\qquad g_2^* = g^* + \varepsilon\omega,\qquad n_1^* = n,\ n_2^* = n - (1 - \varepsilon)\omega .$$

    The capital share of income tends to $1 - \alpha_1$, and the interest rate to

    $$(1 - \alpha_1)\gamma^{\varepsilon/(\varepsilon-1)}(\chi^*)^{-\alpha_1} - \delta .$$

3. If moreover $\rho - n > (1 - \theta)m_1/\alpha_1$, the transversality condition holds and $c^* > 0$.

*Proof.*

*Part 1.* Constant $\dot c/c$ makes the bracket in the $\dot c/c$ equation constant. So the time derivative of

$$\ln(\eta^{1/\varepsilon}\lambda^{\alpha_1}\kappa^{-\alpha_1}\chi^{-\alpha_1})$$

vanishes:

$$\frac1\varepsilon\frac{\dot\eta}{\eta} + \alpha_1\frac{\dot\lambda}{\lambda} - \alpha_1\frac{\dot\kappa}{\kappa} - \alpha_1\frac{\dot\chi}{\chi} = 0 .$$

Write $\dot\eta/\eta$ and $\dot\lambda/\lambda$ as multiples of $\dot\kappa/\kappa$, and $\dot\chi/\chi$ in terms of $\dot\kappa/\kappa$ from the third equation of the system. Solving for
$\dot\kappa/\kappa$ gives the stated equation; the identity was checked symbolically. On $[0, 1)$, $G > 0$ and $G(1) = 0$. Under Assumption 2 the constant
$\alpha_1\alpha_2(1 - \varepsilon)(m_2/\alpha_2 - m_1/\alpha_1)$ is positive. So $\kappa$ increases, cannot reach the rest point $1$ in finite time (uniqueness of solutions of the
$C^1$ scalar equation), and converges to a rest point in $(\kappa(0), 1]$, which can only be $1$. By the relation between $\lambda$ and $\kappa$, $\lambda \to 1$.

*Part 2.*

- As $\kappa, \lambda \to 1$, $\eta \to \gamma^{\varepsilon/(\varepsilon-1)}$ and $\gamma\eta^{1/\varepsilon} \to \gamma^{\varepsilon/(\varepsilon-1)}$.
- *$c^*$.* The $\dot\chi/\chi$ equation with $\dot\chi/\chi \to 0$ gives

    $$\frac c\chi \to \gamma^{\varepsilon/(\varepsilon-1)}(\chi^*)^{-\alpha_1} - \delta - n - \frac{m_1}{\alpha_1},$$

    hence $c \to c^*$ as stated. A constant growth
    rate of a function with a positive finite limit is $0$.

- *$\chi^*$.* With $\dot c/c = 0$ the $\dot c/c$ equation gives

    $$(1 - \alpha_1)\gamma^{\varepsilon/(\varepsilon-1)}(\chi^*)^{-\alpha_1} = \frac{\theta m_1}{\alpha_1} + \rho + \delta,$$

    which is the formula for $\chi^*$. The bracket's
    first term is the marginal product of capital, which gives the interest rate.

- *Aggregate rates.* $z = \dot\chi/\chi + n + m_1/\alpha_1 \to g^*$, and $z_1 = z + \dot\kappa/\kappa \to z$. Also $n_1 = n + \dot\lambda/\lambda \to n$, since $\dot\kappa \to 0$ and $\dot\lambda/\lambda$ is a bounded multiple
    of $\dot\kappa/\kappa$ near $\kappa = 1$. So $g_1 = m_1 + \alpha_1n_1 + (1 - \alpha_1)z_1 \to g^*$. Since $Y/Y_1$ is a smooth function of $\kappa$, $g - g_1 \to 0$.

- *Sector 2.* Near $\kappa = 1$, $G(\kappa)/(1 - \kappa) \to 1/\alpha_1$, so $\frac{d}{dt}\ln(1 - \kappa) \to -(1 - \varepsilon)\omega$. Since $(1 - \lambda)/(1 - \kappa)$ has a positive limit, the same holds
    for $1 - \lambda$. This gives $z_2^*$ and $n_2^*$, and

    $$g_2^* = m_2 + \alpha_2n_2^* + (1 - \alpha_2)z_2^* = g^* + \varepsilon\omega .$$

- *Capital share.* Factor payments $RK_i = (1 - \alpha_i)p_iY_i$ give $Y/(RK) = \kappa/(1 - \alpha_1) + (1 - \kappa)/(1 - \alpha_2)$, so the capital share is $(1 - \alpha_1)(1 - \alpha_2)/(1 - \alpha_1 + \Delta\kappa)$, which tends to $1 - \alpha_1$.

*Part 3.* $\chi$ is bounded and the exponent in the transversality condition is negative. From the formula for $\chi^*$,

$$\frac{c^*}{\chi^*} = \frac{\theta m_1/\alpha_1 + \rho + \delta}{1 - \alpha_1} - \Bigl(\delta + n + \frac{m_1}{\alpha_1}\Bigr).$$

This is positive because $\rho + \theta m_1/\alpha_1 > n + m_1/\alpha_1$. $\square$

The source states these results as its Theorem 1, under its Assumption 3 with a weak inequality, and also asserts that a constant growth path
exists and is unique. Here the existence and uniqueness claim is not stated, and the limit of $\chi$ in part 2 is a hypothesis. The proof is this page's
own.

## Depends on

- [Normalized dynamics of the two-sector economy](normalized-dynamics-of-the-two-sector-economy.md)
- [Factor prices and the capital share in the static equilibrium](factor-prices-and-the-capital-share-in-the-static-equilibrium.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and V. Guerrieri, "Capital deepening and nonbalanced economic growth", *Journal of Political Economy* 116(3):467–498, 2008, <https://doi.org/10.1086/589523>, Section II.D, Assumption 3, Theorem 1 with its proof, equations (30)–(37) (printed pp.480–484).
