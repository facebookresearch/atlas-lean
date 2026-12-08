# Singular Hopf bifurcation at a Leslie–Gower fold

This page is about a slow–fast modified Leslie–Gower predator–prey model in which the predator reproduces slowly and has a weak Allee effect. It asks what the interior equilibrium does when the parameter $\delta$ moves it through the fold point of the prey nullcline, for a small time-scale ratio $\epsilon$.

**Model.** Prey $x$ and predator $y$ (dimensionless) with predators reproducing much more slowly than prey:

$$\frac{dx}{dt} = x(1-x) - \frac{\alpha xy}{\beta + x + y} = f(x,y), \qquad \frac{dy}{dt} = \epsilon\, y\Big(\frac{y}{y+\gamma} - \frac{y}{\delta + \theta x}\Big) = \epsilon\, g(x,y),$$

with $\alpha, \beta, \gamma, \delta, \theta > 0$ and $0 < \epsilon \ll 1$. Here $t$ is the fast time. The prey has a ratio-dependent (Beddington–DeAngelis-type) functional response. The predator has a modified Leslie–Gower carrying capacity $\delta + \theta x$ and a weak Allee effect $y/(y+\gamma)$.

**Critical manifold.** For $\epsilon = 0$ the nontrivial prey nullcline is $y = \phi(x) = (1-x)(\beta + x)/(\alpha - 1 + x)$. If $\beta < 1$ and $\alpha > 1/(1-\beta)$, $\phi$ has a local maximum (a generic fold point $Q = (x_m, y_m)$, with $y_m = \phi(x_m)$) at

$$x_m = 1 - \alpha + \sqrt{\alpha(\alpha - 1 - \beta)},$$

splitting the curve into an attracting branch $S^a_0$ ($x > x_m$) and a repelling branch $S^r_0$ ($x < x_m$). An interior equilibrium is a point with $x > 0$ and $y > 0$ where this curve meets the predator nullcline $y = \delta - \gamma + \theta x$, the set where $g = 0$ and $y > 0$. The interior equilibrium passes through $Q$ when

$$\delta = \delta_* = (\theta + 2)\big(\alpha - \sqrt{\alpha(\alpha - 1 - \beta)} - 1\big) + \gamma - \beta + 1.$$

**Parameter regions.** Let $D = (\alpha\theta + \delta - \gamma + \beta - \theta - 1)^2 - 4(1+\theta)\big((\alpha - 1)(\delta - \gamma) - \beta\big)$ and consider the parameter regions

$$R_1:\ D > 0,\ \beta < 1,\ \alpha > \tfrac{1}{1-\beta},\ \delta > \gamma + \tfrac{\beta}{\alpha-1},\ \theta(\alpha-1) + \tfrac{\alpha\beta}{\alpha-1} < 1; \qquad R_3:\ \beta < 1,\ \alpha > \tfrac{1}{1-\beta},\ 0 \le \gamma - \delta < 1 \ \text{or}\ \gamma < \delta < \gamma + \tfrac{\beta}{\alpha-1}$$

(the source's regions; its Lemma 6 asserts that $E_{2*}$ exists there, which fails as printed, e.g. $(\alpha,\beta,\gamma,\delta,\theta)=(3,0.1,0.1,10,0.01)\in R_1$ has no interior equilibrium; at $\delta=\delta_*$ the interior equilibrium at $Q$ exists regardless, since $x_m\in(0,1)$ and $y_m=\phi(x_m)>0$). Here $\partial_x^2 f$ is the second partial derivative of $f$ with respect to $x$.

**Hopf bifurcation.** A Hopf bifurcation of an equilibrium at a parameter value is a crossing of the imaginary axis, at that value, by a pair of complex conjugate eigenvalues of the linearization at the equilibrium, from which a small periodic orbit is born. It is singular when, as here, the equilibrium tends to the fold point $Q$ as $\epsilon \to 0$. The value $\delta_H(\sqrt\epsilon)$ is the value of $\delta$ at which this happens, written as a function of $\sqrt\epsilon$.

**Theorem.** Suppose the parameters at $\delta = \delta_*$ lie in $R_1 \cup R_3$ and the fold is nondegenerate: $\partial_x^2 f(x_m, y_m) = 2\big(\alpha y_m(\beta + y_m)/(\beta + x_m + y_m)^3 - 1\big) \ne 0$. Then for small $\epsilon$, near $\delta = \delta_*$ there is an equilibrium near $Q$, and it undergoes a (singular) Hopf bifurcation at a parameter value $\delta_H(\sqrt\epsilon) = \delta_* + O(\epsilon)$.

## Expansion

Away from the fold, Fenichel theory gives slow manifolds near $S^a_0$ and $S^r_0$. At the fold, blow-up (Krupa–Szmolyan) shows that a canard point arises when the slow nullcline crosses the fold, producing the Hopf curve.

The source computes more than this page states. In normal-form coefficients $a_i$, $a_{ij}$, $b$, $b_{ij}$ of the system at the canard point, it gives the criticality coefficient $A = -a_2 + 3a_3 - 2a_4 - 2a_5$ (supercritical Hopf if $A < 0$, subcritical if $A > 0$) and the expansion $\delta_H = \delta_* + \frac{b\,b_{01}(y_m+\gamma)^2}{2y_m^2}\epsilon + O(\epsilon^{3/2})$. Neither is part of this statement, which needs neither the normal-form coefficients nor that expansion.

## Sources

- Tapan Saha and Pallav Jyoti Pal, "Unveiling the dynamics of canard cycles and global behaviour in a singularly perturbed predator–prey system with Allee effect in predator", Computational and Applied Mathematics 43 (2024), 86, <https://doi.org/10.1007/s40314-024-02603-y>; numbering as in arXiv:2306.13433: the theorem on singular Hopf bifurcation (Theorem sf_singular_Hopf), section "Singular Hopf Bifurcation and Canard Cycles".
