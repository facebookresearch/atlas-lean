# Full self-financing with generalized demand

In the economy with [generalized aggregate demand with public debt](generalized-aggregate-demand-with-public-debt.md), suppose Assumptions 1 and 2 hold. For $\rho \in [0, 1)$ let $g(\rho) = 1 + \delta\beta\omega\rho/(1 - \beta\omega\rho)$ and,
where the denominator is nonzero,

$$h(\rho, \tau_d) = \frac{1 - \tau_d - \beta\rho}{\tau_y} - \frac{M_d - \tau_dM_yg(\rho)}{1 - M_y(1 - \tau_y)g(\rho)} .$$

**Theorem 3, for equilibria of the form (D.23).**

1. There is exactly one $\rho_d^{\mathrm{full}} \in (0, 1)$ with $1 - M_y(1 - \tau_y)g(\rho_d^{\mathrm{full}}) > 0$ and $h(\rho_d^{\mathrm{full}}, 0) = 0$.
2. For every sufficiently small $\tau_d > 0$ there are unique $\rho_d \in (0, 1)$, $\rho_\varepsilon$, $\chi_d$ and $\chi_\varepsilon$ such that the path with

    $$y_t = \chi_dd_t + \chi_\varepsilon\varepsilon_t,\qquad \mathbb E_t[d_{t+1}] = \rho_dd_t + \rho_\varepsilon\varepsilon_t,$$

    together with the Phillips curve and $d_0 = -\frac{D_{ss}}{Y_{ss}}\pi_0$, satisfies the demand relation and the government budget. They are continuous in $\tau_d$, $\chi_d, \chi_\varepsilon > 0$, and
    $\rho_d \to \rho_d^{\mathrm{full}}$ as $\tau_d \to 0$.

3. Along these paths, $\nu \to 1$ as $\tau_d \to 0$, and $\mathbb E_t[d_{t+k}] \to 0$ as $k \to \infty$.
4. *Determinacy.* For every sufficiently small $\tau_d > 0$, every bounded equilibrium has the form of part 2, so the path of part 2 is the unique bounded
    equilibrium.

*Proof.*

- *Matching coefficients.* For a path of this form and $k \ge 1$,

    $$\mathbb E_t[d_{t+k}] = \rho_d^{k-1}(\rho_dd_t + \rho_\varepsilon\varepsilon_t) .$$

    The government budget holds in expectation exactly when
    $\rho_d = (1 - \tau_d - \tau_y\chi_d)/\beta$ and $\rho_\varepsilon = (1 - \tau_d - \tau_y\chi_\varepsilon)/\beta$, the source's (D.24). Matching the coefficients of $d_t$ and $\varepsilon_t$ in the demand relation
    gives the source's (D.25)–(D.26):

    $$\chi_d = M_d + M_y[(1 - \tau_y)\chi_d - \tau_d]g(\rho_d),$$

    $$\chi_\varepsilon = M_y\Bigl(1 + (1 - \tau_y)\chi_\varepsilon - \tau_d + \delta\bigl((1 - \tau_y)\chi_d - \tau_d\bigr)\frac{\beta\omega}{1 - \beta\omega\rho_d}\rho_\varepsilon\Bigr) .$$

    Eliminating $\chi_d$ between (D.24) and (D.25) gives $h(\rho_d, \tau_d) = 0$.

- *Part 1.* Write $A = M_y(1 - \tau_y) \in [0, 1)$. Since $g$ is continuous and increasing, $1 - Ag(\rho)$ is decreasing, so on the set where it is positive,
    $h(\cdot, 0) = (1 - \beta\rho)/\tau_y - M_d/(1 - Ag(\rho))$ is continuous and strictly decreasing. Also $h(0, 0) = 1/\tau_y - M_d/(1 - A) > 0$, because $M_d\tau_y \le M_y\tau_y < 1 - A$.
    - If $Ag(1) \ge 1$, let $\bar\rho \in (0, 1]$ be the point with $Ag(\bar\rho) = 1$. Then $h(\rho, 0) \to -\infty$ as $\rho \uparrow \bar\rho$, so there is exactly one root in $(0, \bar\rho)$, and for
        $\rho \in (\bar\rho, 1)$ the denominator is negative.

    - If $Ag(1) < 1$, then $h(\cdot, 0)$ is defined and strictly decreasing on $[0, 1]$, and Assumption 2, with $g(1) = 1 + \delta\sum_{k\ge1}(\beta\omega)^k$, is exactly $h(1, 0) < 0$, so there is
        exactly one root in $(0, 1)$.

- *Part 2.* Near $(\rho_d^{\mathrm{full}}, 0)$, $h$ is continuously differentiable, and

    $$\frac{\partial h}{\partial\rho}(\rho_d^{\mathrm{full}}, 0) = -\frac\beta{\tau_y} - \frac{M_dAg'(\rho_d^{\mathrm{full}})}{(1 - Ag(\rho_d^{\mathrm{full}}))^2} < 0 .$$

    By the implicit function theorem there is a continuous root $\rho_d(\tau_d)$ for small $\tau_d \ge 0$, which lies in $(0, 1)$ for small $\tau_d$.

    It is the only root in $(0, 1)$. Write the second term of $h$ as $F(\rho) = (M_d - \tau_dM_yg)/(1 - Ag)$; then

    $$F'(\rho) = \frac{g'(\rho)(M_dA - \tau_dM_y)}{(1 - Ag(\rho))^2},$$

    so if $A > 0$ and $\tau_d < M_dA/M_y$, $h(\cdot, \tau_d)$ is strictly decreasing on each interval where $1 - Ag \ne 0$; if $A = 0$, $\partial h/\partial\rho = -\beta/\tau_y + \tau_dM_yg'$ is negative
    for small $\tau_d$, as $g'$ is bounded on $[0, 1]$. Where $1 - Ag < 0$, the numerator $M_d - \tau_dM_yg$ is positive for small $\tau_d$, so $h > 0$ there. Hence $h(\cdot, \tau_d)$ has at
    most one root in $(0, 1)$, and $\chi_d$, $\rho_\varepsilon$ and $\chi_\varepsilon$ are then determined by (D.24) and the linear equation below. Then $\chi_d = (1 - \tau_d - \beta\rho_d)/\tau_y$ tends to
    $(1 - \beta\rho_d^{\mathrm{full}})/\tau_y > 0$. With $K = (1 - \tau_y)\chi_d - \tau_d$ and $x = \delta KM_y\beta\omega/(\beta(1 - \beta\omega\rho_d))$, substituting $\rho_\varepsilon$ into the equation for $\chi_\varepsilon$ gives

    $$\chi_\varepsilon\bigl(1 - A + \tau_yx\bigr) = M_y(1 - \tau_d) + (1 - \tau_d)x,$$

    and at $\tau_d = 0$ both $x \ge 0$ and $1 - A > 0$, so $\chi_\varepsilon > 0$ for small $\tau_d$. Then $\pi_t$ is given by the Phillips curve, and $d_0$ by $d_0 = -\frac{D_{ss}}{Y_{ss}}\pi_0$, which is linear in
    $d_0$ and $\varepsilon_0$ with a positive coefficient on $d_0$ after rearranging, as $\chi_d, \chi_\varepsilon > 0$ and $\rho_d \in (0, 1)$.

- *Part 3.* $\mathbb E_t[d_{t+k}] = \rho_d^{k-1}\mathbb E_t[d_{t+1}] \to 0$ since $\rho_d < 1$. By the source's identity (21),

    $$1 - \nu = \frac{\tau_d}{\varepsilon_0}\Bigl(\varepsilon_0 + \sum_{k\ge0}\beta^k\mathbb E_0[d_k]\Bigr) .$$

    Since $\rho_d$
    stays below some $\bar r < 1$ and $\rho_\varepsilon$, $\chi_d$, $\chi_\varepsilon$ and $d_0/\varepsilon_0$ stay bounded as $\tau_d \to 0$, the sum is bounded by a constant times $|\varepsilon_0|$, so $1 - \nu \to 0$.

- *Part 4, recursive form.* If $\delta = 0$, the demand relation gives $y_t$ as a fixed linear function of $d_t$ and $\varepsilon_t$, which is the form of part 2. Let $\delta > 0$.
    Along a bounded equilibrium, the expected discounted future disposable income

    $$V_t = \mathbb E_t\Bigl[\sum_{k\ge1}(\beta\omega)^k(y_{t+k} - t_{t+k})\Bigr]$$

    is bounded, since $\beta\omega < 1$, and satisfies

    $$V_t = \beta\omega\,\mathbb E_t\bigl[(y_{t+1} - t_{t+1}) + V_{t+1}\bigr] .$$

    The demand relation gives $y_t = ad_t + b\varepsilon_t + cV_t$ with $a = (M_d - \tau_dM_y)/(1 - A)$, $b = M_y(1 - \tau_d)/(1 - A)$ and $c = \delta M_y/(1 - A) > 0$. With the
    budget in expectation, this gives $\mathbb E_t[(d_{t+1}, V_{t+1})] = N(d_t, V_t) + n\varepsilon_t$ for a matrix $N$ and a vector $n$.

- *Part 4, roots.* Multiplying out shows that $\beta^2\omega(1 - A + A\delta)\det(\lambda I - N) = Q(\lambda)$, where

    $$Q(\lambda) = (1 - \tau_d - \beta\lambda)\bigl(1 - A - \beta\omega\lambda(1 - A + A\delta)\bigr) - \tau_y\bigl(M_d(1 - \beta\omega\lambda) - \tau_dM_y(1 - \beta\omega\lambda + \delta\beta\omega\lambda)\bigr),$$

    a quadratic with positive leading coefficient $\beta^2\omega(1 - A + A\delta)$; on $[0, 1]$, away from $\bar\rho$, $Q = \tau_y(1 - \beta\omega\lambda)(1 - Ag)h$. At $\tau_d = 0$, $Q(0) = 1 - A - \tau_yM_d > 0$, and by part 1,
    $Q < 0$ on $(\rho_d^{\mathrm{full}}, 1]$, including at $\bar\rho$ where $1 - Ag = 0$; so $N$ has one eigenvalue in $(0, 1)$ and one above $1$. By continuity of the roots in $\tau_d$, this holds
    for small $\tau_d > 0$.

- *Part 4, determinacy.* Let $\lambda_u > 1$ be the larger eigenvalue, $w = (w_d, w_V)$ a left eigenvector, and $u_t = w\cdot(d_t, V_t) + (w\cdot n/\lambda_u)\varepsilon_t$. Then
    $\mathbb E_t[u_{t+1}] = \lambda_uu_t$, so on a bounded path $u_t = \lambda_u^{-k}\mathbb E_t[u_{t+k}] \to 0$ and $u_t = 0$. Here $w_V \ne 0$, since the entry of $N$ in row $1$, column $2$ is
    $-\tau_yc/\beta \ne 0$. So $V_t$, and hence $y_t$, is a fixed linear function of $d_t$ and $\varepsilon_t$, which is the form of part 2, and part 2's uniqueness applies. $\square$

The source states Theorem 3 for "the equilibrium degree of self-financing" with $\nu \to 1$ from below, and its proof constructs an equilibrium of this form
with $\chi_d, \chi_\varepsilon > 0$ and $\rho_d \in (0, 1)$, unique among such paths as in its footnote 24; this page states these equilibria and the limits, and does
not state that $\nu$ approaches $1$ from below. Part 4 is this page's own routine completion. The source's extension to its variant fiscal rule, in its Additional Materials, is not stated here. The proofs follow the
source's Appendix D.6, with the monotonicity of $h(\cdot, 0)$ and the positivity of $\chi_\varepsilon$ checked here.

## Depends on

- [Generalized aggregate demand with public debt](generalized-aggregate-demand-with-public-debt.md)

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 4.1, equation (21) (p.1366), Section 5.2, Theorem 3 and footnote 24 (p.1377), and Supplemental Material, Appendix D.6, equations (D.23)–(D.26) and the proof (pp.22–23).
