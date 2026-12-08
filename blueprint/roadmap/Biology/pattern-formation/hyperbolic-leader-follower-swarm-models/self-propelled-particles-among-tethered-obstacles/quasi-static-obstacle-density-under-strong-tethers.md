# Quasi-static obstacle density under strong tethers

Obstacles are tethered by linear springs
to anchor points $y$ distributed with density $\rho_A \equiv 1$. They are pushed by self-propelled
particles (SPPs) through a smooth even interaction kernel $\phi$. The obstacle distribution
$f(x, y, t)$ satisfies

$$ \partial_t f + \nabla_x \cdot (\tilde v f) = \frac{1}{\gamma}\, \nabla_x \cdot \big((x - y) f +
\delta \nabla_x f\big), \qquad \tilde v = -\frac{1}{\eta} \nabla_x \bar\rho_g, \quad \bar\rho_g =
\phi * \rho_g , $$

where $\gamma = \eta/\kappa > 0$ is the ratio of friction $\eta > 0$ to spring stiffness,
$\delta > 0$ is the scaled obstacle noise, and $\rho_g \ge 0$ is the SPP density, in dimension
$n \ge 1$; the convolution $\bar\rho_g = \phi * \rho_g$ exists. Expand
$f = f_0 + \gamma f_1 + \gamma^2 f_2 + O(\gamma^3)$, with $\int f\,dx = 1$ for each anchor.

Precisely, the statement assumes that $\bar\rho_g$ is smooth in $(x, t)$ and bounded with all its
derivatives; that for all $\gamma, \delta > 0$ the solution $f$ is smooth, nonnegative and
integrable in $x$ and in $y$; that for each $\delta > 0$ the coefficients $f_0, f_1, f_2$ are smooth
and Schwartz in $x$ and in $y$, with $\int f_0\,dx = 1$ and $\int f_1\,dx = \int f_2\,dx = 0$, and
solve $A_y f_0 = 0$, $A_y f_1 = \partial_t f_0 + \nabla_x \cdot (\tilde v f_0)$ and
$A_y f_2 = \partial_t f_1 + \nabla_x \cdot (\tilde v f_1)$, where
$A_y u = \nabla_x \cdot \big((x - y) u + \delta \nabla_x u\big)$; that the remainder
$f - f_0 - \gamma f_1 - \gamma^2 f_2$ is $O(\gamma^3)$ as $\gamma \to 0^+$ for each $\delta > 0$ and
all $x, y, t$, and that for each $(x, t)$ there are $C, \varepsilon > 0$ such that, for
$\gamma, \delta \in (0, \varepsilon)$, it is integrable in $y$ and its integral over $y$ is at most
$C\gamma^3$ in absolute value; and that for each $\gamma > 0$ the macroscopic density
$\rho_f = \int f\,dy$ has a limit $\rho_0$ as $\delta \to 0^+$ at every $(x, t)$.

**Theorem 2 and Lemma 2.** Write $M_\delta(z) = (2\pi\delta)^{-n/2} e^{-|z|^2/(2\delta)}$. Then
$f_0 = M_\delta(x - y)$. Because $\tilde v = \nabla V$ with $V = -\bar\rho_g/\eta$,

$$ f_1(x, y) = \frac{1}{\delta} M_\delta(x - y)\big(V(x) - (M_\delta * V)(y)\big). $$

Consequently the macroscopic obstacle density $\rho_f = \int f\,dy$ is

$$ \rho_f = 1 - \frac{\gamma}{\delta\eta}\big[\bar\rho_g - M_{2\delta} * \bar\rho_g\big] -
\frac{\gamma^2}{\eta}\, \partial_t \Delta_x \bar\rho_g + \frac{\gamma^2}{\eta^2} N(\bar\rho_g) +
O(\gamma^2 \delta) + O(\gamma^3), $$

with $N(\rho) = \tfrac{1}{2}\big((\Delta\rho)^2 - H(\rho) : H(\rho)\big)$, where $H$ is the Hessian.
The limit $\rho_0$ satisfies

$$ \rho_0 = 1 + \frac{\gamma}{\eta}\Delta_x \bar\rho_g - \frac{\gamma^2}{\eta}\partial_t \Delta_x
\bar\rho_g + \frac{\gamma^2}{\eta^2} N(\bar\rho_g) + O(\gamma^3), $$

which equals $\det J_Y - \tfrac{\gamma^2}{\eta}\partial_t \Delta_x \bar\rho_g + O(\gamma^3)$ for the
displacement map $Y(x) = x + \tfrac{\gamma}{\eta}\nabla_x \bar\rho_g(x)$. All remainders are
pointwise in $(x, t)$, as $(\gamma, \delta) \to (0^+, 0^+)$ for $\rho_f$ and as $\gamma \to 0^+$ for
$\rho_0$.

## Sources

- Aceves-Sanchez P, Degond P, Keaveny EE, Manhart A, Merino-Aceituno S, Peurichard D. Large-scale dynamics of self-propelled particles moving through obstacles: model derivation and pattern formation. *Bulletin of Mathematical Biology* 82 (2020) 129. <https://doi.org/10.1007/s11538-020-00805-z>. PMCID: PMC7519010.
