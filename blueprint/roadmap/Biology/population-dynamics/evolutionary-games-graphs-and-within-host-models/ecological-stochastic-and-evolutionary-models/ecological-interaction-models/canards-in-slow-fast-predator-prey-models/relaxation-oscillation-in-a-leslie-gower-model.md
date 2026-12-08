# Relaxation oscillation in a Leslie–Gower model

This page is about a slow–fast modified Leslie–Gower predator–prey model with a weak Allee effect in the slowly reproducing predator. It asks whether, when the interior equilibrium lies left of the fold of the prey nullcline, the system has a large periodic orbit made of slow drifts and fast jumps, and whether that orbit is unique and stable.

**Model.** Prey $x$ and predator $y$ (dimensionless) with predators reproducing much more slowly than prey:

$$\frac{dx}{dt} = x(1-x) - \frac{\alpha xy}{\beta + x + y} = f(x,y), \qquad \frac{dy}{dt} = \epsilon\, y\Big(\frac{y}{y+\gamma} - \frac{y}{\delta + \theta x}\Big) = \epsilon\, g(x,y),$$

with $\alpha, \beta, \gamma, \delta, \theta > 0$ and $0 < \epsilon \ll 1$. Here $t$ is the fast time, and the slow flow on a critical manifold is $dy/d\tau = g$ with $\tau = \epsilon t$. The prey has a ratio-dependent (Beddington–DeAngelis-type) functional response. The predator has a modified Leslie–Gower carrying capacity $\delta + \theta x$ and a weak Allee effect $y/(y+\gamma)$.

**Critical manifolds.** For $\epsilon = 0$ the nontrivial prey nullcline is $y = \phi(x) = (1-x)(\beta + x)/(\alpha - 1 + x)$. If $\beta < 1$ and $\alpha > 1/(1-\beta)$, $\phi$ has a local maximum (a generic fold point $Q = (x_m, y_m)$, with $y_m = \phi(x_m)$) at

$$x_m = 1 - \alpha + \sqrt{\alpha(\alpha - 1 - \beta)},$$

splitting the curve into an attracting branch $S^a_0$ ($x > x_m$) and a repelling branch $S^r_0$ ($x < x_m$). The prey-free axis $x = 0$ is a second critical manifold, meeting the first at the transcritical point $P = (0, \beta/(\alpha-1))$. The axis attracts the fast flow above $P$ and repels it below $P$.

**Region and equilibrium.** The region is

$$R_3:\ \beta < 1,\ \alpha > \tfrac{1}{1-\beta},\ 0 \le \gamma - \delta < 1 \ \text{or}\ \gamma < \delta < \gamma + \tfrac{\beta}{\alpha-1}.$$

The interior equilibrium $E_{2*} = (x_{2*}, y_{2*})$ is a point with $x_{2*} > 0$ and $y_{2*} > 0$ where the prey nullcline $y = \phi(x)$ meets the predator nullcline $y = \delta - \gamma + \theta x$, the set where $g = 0$ and $y > 0$.

**Singular cycle.** On the axis $x = 0$ we have $\partial_x f(0,y) = (\beta - (\alpha-1)y)/(\beta + y)$ and $g(0,y) = y^2(\delta - \gamma - y)/(\delta(y+\gamma))$. The exit height $y'$ is the unique solution with $\max(0, \delta - \gamma) < y' < \beta/(\alpha-1)$ of the entry–exit relation $\int_{y'}^{y_m} \partial_x f(0,y)/g(0,y)\,dy = 0$. A trajectory that reaches the axis near height $y_m$ leaves it near height $y'$. Let $x' > x_m$ be the point with $\phi(x') = y'$. The singular slow–fast cycle $\Gamma_0$ runs from $(0, y_m)$ down the axis $x = 0$ by the slow flow to $(0, y')$. It then follows the fast fiber $y = y'$ to $(x', y')$ on $S^a_0$, follows the slow flow along $S^a_0$ up to $Q$, and follows the fast fiber $y = y_m$ from $Q$ back to $(0, y_m)$.

**Terms in the statement.** A relaxation oscillation is a periodic orbit of the system with $\epsilon > 0$ that alternates slow motion near attracting critical manifolds with fast jumps between them. A tubular neighborhood of $\Gamma_0$ is a thin open set of points close to $\Gamma_0$. A periodic orbit is strictly attracting when all nearby orbits approach it. The characteristic multiplier of $\Gamma_\epsilon$, in the sense of the source, is its nontrivial characteristic (Floquet) exponent: the integral over one period, in the fast time $t$, of the divergence $\partial_x f + \epsilon\,\partial_y g$ along $\Gamma_\epsilon$. Its exponential is the nontrivial Floquet multiplier, so a bound above by $-K/\epsilon$ says that this Floquet multiplier is at most $e^{-K/\epsilon}$. Convergence to the singular cycle is in Hausdorff distance.

**Theorem.** In region $R_3$ with the interior equilibrium to the left of the fold ($x_{2*} < x_m$), for each small $\epsilon > 0$ there is a unique relaxation oscillation $\Gamma_\epsilon$ in a tubular neighborhood of the singular slow–fast cycle (slow drift down the predator axis, fast jump to $S^a_0$, slow drift to $Q$, fast jump back to $x = 0$); it is strictly attracting, with characteristic multiplier bounded by $-K/\epsilon$ for some $K > 0$, and converges to the singular cycle as $\epsilon \to 0$.

## Expansion

Away from the fold, Fenichel theory gives slow manifolds near $S^a_0$ and near the attracting part of the axis $x = 0$. Along the predator axis, the Entry–Exit (way-in/way-out) function determines where trajectories leave $x = 0$ after a slow passage past the transcritical point. A return map on a transverse section near $Q$ contracts at rate $e^{-c/\epsilon}$, so it has a unique fixed point: the relaxation cycle. Ecologically: when predators are slow, prey crash and recover in bursts, with the switching thresholds set by the hump of the prey nullcline.

## Sources

- Tapan Saha and Pallav Jyoti Pal, "Unveiling the dynamics of canard cycles and global behaviour in a singularly perturbed predator–prey system with Allee effect in predator", Computational and Applied Mathematics 43 (2024), 86, <https://doi.org/10.1007/s40314-024-02603-y>; numbering as in arXiv:2306.13433: the theorem on relaxation oscillation (Theorem sf_relaxation), section "Relaxation Oscillation".
