# Canard explosion in a Leslie–Gower Allee model

This page is about a slow–fast modified Leslie–Gower predator–prey model with a weak Allee effect in the slowly reproducing predator. It asks how periodic orbits that follow the repelling part of the prey nullcline (canard cycles) depend on the parameter $\delta$ near the value where the interior equilibrium sits at the fold.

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

**Cycles and slow manifolds.** At $\epsilon = 0$ and $\delta = \delta_*$, a singular canard cycle of height $s$ is the closed curve made of the fast fiber $y = s$ (a horizontal line along which only $x$ moves) between a point of $S^r_0$ and a point of $S^a_0$, together with the arcs of $S^r_0$ and $S^a_0$ from these two points up to $Q$. For small $\epsilon > 0$, Fenichel theory perturbs $S^a_0$ and $S^r_0$, away from $Q$, to invariant curves within $O(\epsilon)$ of them. A canard cycle is a periodic orbit of the system with $\epsilon > 0$ that passes near $Q$ and then stays near the repelling slow manifold for a time of order one. The small Hopf cycle is the small periodic orbit that the equilibrium near $Q$ sheds at its singular Hopf bifurcation.

**Theorem.** Suppose the parameters at $\delta = \delta_*$ lie in $R_1 \cup R_3$ and the fold is nondegenerate: $\partial_x^2 f(x_m, y_m) = 2\big(\alpha y_m(\beta + y_m)/(\beta + x_m + y_m)^3 - 1\big) \ne 0$. Then for small $\epsilon$, for each height $s$ of a singular canard cycle (through $Q$, along $S^a_0$ and $S^r_0$ and a fast fiber $y = s$), there is a smooth family of canard cycles at parameter values $\delta(s,\sqrt\epsilon)$ with $|\delta(s,\sqrt\epsilon) - \delta_c(\sqrt\epsilon)| \le e^{-1/\epsilon^K}$ for a constant $K > 0$, where $\delta_c(\sqrt\epsilon)$ (the *maximal canard* value) is the parameter value near $\delta_*$ at which the attracting and repelling slow manifolds $S^a_\epsilon$ and $S^r_\epsilon$, the Fenichel perturbations of $S^a_0$ and $S^r_0$ continued past $Q$, coincide, converging to the singular cycle in Hausdorff distance: the small Hopf cycle grows into a large oscillation within an exponentially small $\delta$-window (canard explosion).

## Expansion

Away from the fold, Fenichel theory gives slow manifolds near $S^a_0$ and $S^r_0$. At the fold, blow-up (Krupa–Szmolyan) shows that a canard point arises when the slow nullcline crosses the fold, producing the Hopf and maximal canard curves.

The source computes more than this page states. It gives an expansion of $\delta_c$ in normal-form coefficients of the system at the canard point, whose printed form lacks the factor $\epsilon$ in its first-order term. It also proves existence of a homoclinic orbit at $\delta = \delta_c$. Neither is part of this statement, which needs neither the normal-form coefficients nor that expansion.

## Sources

- Tapan Saha and Pallav Jyoti Pal, "Unveiling the dynamics of canard cycles and global behaviour in a singularly perturbed predator–prey system with Allee effect in predator", Computational and Applied Mathematics 43 (2024), 86, <https://doi.org/10.1007/s40314-024-02603-y>; numbering as in arXiv:2306.13433: the theorem on canard explosion (Theorem canard explosion), section "Singular Hopf Bifurcation and Canard Cycles".
