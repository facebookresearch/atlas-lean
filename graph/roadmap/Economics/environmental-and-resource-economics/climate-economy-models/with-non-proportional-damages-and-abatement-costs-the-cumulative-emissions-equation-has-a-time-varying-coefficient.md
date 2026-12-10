# With non-proportional damages and abatement costs the cumulative-emissions equation has a time-varying coefficient

The source's footnote 9 extends the [model without the warming delay](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md) to marginal damages and marginal abatement costs that are not proportional to output. Work with per-capita output $q$ and consumption $c$, with welfare $\int_0^\infty e^{(n-\rho)t}c^{1-\eta}/(1-\eta)\, dt$, warming $T = \zeta S$, and exponents $\xi$ and $\Phi$ such that along the path

$$
\frac{\partial q}{\partial E} = q^{\Phi}(\phi - \varphi E), \qquad \frac{\partial q}{\partial S} = -q^{\xi}\gamma\zeta^2 S.
$$

The first-order conditions of the per-capita current-value Hamiltonian, with discount rate $\rho - n$ and a multiplier $\lambda$ for cumulative emissions, are taken as hypotheses:

$$
\lambda = c^{-\eta}q^{\Phi}(\phi - \varphi E), \qquad \dot\lambda = (\rho - n)\lambda - c^{-\eta}q^{\xi}\gamma\zeta^2 S.
$$

Balanced growth is the hypothesis $\dot c/c = \dot q/q = \tilde g$ (constant), so $q(t) = q_0 e^{\tilde g t}$ with $q_0 = q(0) > 0$.

**Theorem.** Suppose $c, q > 0$ and $E = \dot S$ are differentiable, with $\gamma, \zeta, \varphi > 0$. Under these conditions,

$$
\ddot S = a_\Phi\,\dot S + \beta(t)\, S - a_\Phi\,\frac{\phi}{\varphi}, \qquad a_\Phi = \rho - n + (\eta - \Phi)\tilde g, \qquad \beta(t) = \frac{\gamma\zeta^2}{\varphi}\, q_0^{\xi - \Phi}e^{(\xi - \Phi)\tilde g t}.
$$

This equation is linear in $(S, \dot S)$ for all exponents. Its coefficients are constant if and only if $(\xi - \Phi)\tilde g = 0$, that is, $\xi = \Phi$ or $\tilde g = 0$. The remaining degenerate case, a vanishing coefficient $\gamma\zeta^2/\varphi = 0$, is excluded here by $\gamma, \zeta, \varphi > 0$. With $\xi = \Phi = 1$ it is the equation of the model without delay, with $b_0 = \gamma\zeta^2/\varphi$ and $a = \rho - n + (\eta - 1)\tilde g$.

**Proof.** Put $w = c^{-\eta}q^{\Phi} > 0$ and $m = \phi - \varphi E$, so $\lambda = wm$ and $\dot w/w = -\eta\tilde g + \Phi\tilde g$. Then $\dot w\, m + w\dot m = (\rho - n)wm - c^{-\eta}q^{\xi}\gamma\zeta^2 S$. Dividing by $w$,

$$
\dot m = (\rho - n + (\eta - \Phi)\tilde g)\, m - q^{\xi - \Phi}\gamma\zeta^2 S.
$$

With $\dot m = -\varphi\ddot S$, $m = -\varphi(\dot S - \phi/\varphi)$ and $q^{\xi - \Phi} = q_0^{\xi - \Phi}e^{(\xi - \Phi)\tilde g t}$, dividing by $-\varphi$ gives the equation. The coefficient $\beta(t)$ is a positive multiple of $e^{(\xi - \Phi)\tilde g t}$, which is constant in $t$ exactly when $(\xi - \Phi)\tilde g = 0$. For $\xi = \Phi = 1$, $\beta = \gamma\zeta^2/\varphi$ and $a_1 = a$.

The source states the analogous equation in its model with delay, where $b$ carries the delay factor of [the reduction](reduction-to-a-linear-equation-for-cumulative-emissions.md), and notes that it is linear when $\xi = \Phi$. The equation is linear in $S$ for all $\xi$ and $\Phi$; the condition $\xi = \Phi$ (or $\tilde g = 0$, or a vanishing coefficient $b$) gives constant coefficients, on which the closed form of [solutions of the cumulative-emissions equation](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md) depends.

## Depends on

- [Peak warming when warming responds instantly to cumulative emissions](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md)

## Proof depends on

None.

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: footnote 9, printed p. 116.
