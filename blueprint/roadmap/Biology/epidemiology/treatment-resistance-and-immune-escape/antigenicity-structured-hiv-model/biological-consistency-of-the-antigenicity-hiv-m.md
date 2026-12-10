# Biological consistency of the antigenicity HIV model

This page asks whether the single-antigenicity version of the antigenicity model of HIV dynamics is biologically meaningful. The question is whether a solution that starts with positive healthy lymphocytes and non-negative infected lymphocytes and virions can ever leave that admissible set of states.

**Model.** The antigenicity model of HIV dynamics tracks, for each antigenicity class $j$, healthy CD4 lymphocytes $T_j$ adapted to that class, infected lymphocytes $U_j$, infectious virions $V_j$ and non-infectious virions $W_j$. Lymphocytes are produced constitutively, are recruited in proportion to the virus load of their own antigenicity, kill only viruses of matching antigenicity, and are infected through a saturating function $J$ of the virus-to-lymphocyte ratio. With a single antigenicity class (so mutation disappears) and after scaling cell numbers by the uninfected equilibrium $T_{\mathrm{equil}}$ (the constitutive production rate of lymphocytes divided by their natural death rate), the system reads

$$\frac{dT}{dt} = \beta(1 - T) - \frac{T}{\tau} J\Big(\frac{V}{T}\Big) + \omega (V + W) T, \qquad \frac{dU}{dt} = \frac{T}{\tau} J\Big(\frac{V}{T}\Big) - \alpha U,$$

$$\frac{dV}{dt} = a\theta U - \zeta V T, \qquad \frac{dW}{dt} = a(1-\theta) U - \zeta W T,$$

where time is in days, $T, U, V, W$ are the scaled numbers of healthy lymphocytes, infected lymphocytes, infectious virions and non-infectious virions, $\beta$ is the natural death rate of healthy lymphocytes, $\tau$ the time constant of infection, $\alpha$ the death rate of infected lymphocytes, $a$ the virus production rate (burst) of an infected lymphocyte, $\theta \in (0,1)$ is the infectious fraction of the burst $a$, $\omega$ is the antigen-driven lymphocyte production rate and $\zeta$ the lymphocyte killing rate of virions.

**Hypotheses.** $\beta, \tau, \omega, \alpha, \zeta > 0$ and $0 < \theta < 1$; $J$ is concave on $[0,\infty)$, $J(0) = 0$, $J'(0) = 1$, $J(x) \to 1$ as $x \to \infty$, and $J$ is bounded on $(-\infty, 0]$ (for example $J = \tanh$). The admissible set is $\mathcal{B} = \{(T,U,V,W) : T > 0,\ U, V, W \ge 0\}$.

**Theorem.** The solution with initial condition in $\mathcal{B}$ remains in $\mathcal{B}$; in particular $T(t) > 0$ for as long as the solution is defined.

## Expansion

Positivity is proved by contradiction at the first time a component reaches the boundary of $\mathcal{B}$, distinguishing according to how many of $U, V, W$ vanish initially; $T$ cannot reach $0$ because $\beta(1-T) > 0$ near $T = 0$ while $T J(V/T)/\tau$ stays bounded. The infection term $T J(V/T)/\tau$ replaces mass action; it behaves like $V/\tau$ when virus is scarce and saturates at $T/\tau$ when virus is abundant.

## Sources

- F. Dubois, H. V. J. Le Meur and C. Reiss, "Mathematical modeling of antigenicity for HIV dynamics", MathS In Action 3 (2010), no. 1, 1–35; arXiv:0810.2988: Theorem 7 (biological consistency), Section 4-1. <https://doi.org/10.48550/arXiv.0810.2988>. Published version: MathematicS In Action 3(1) (2010), 1–35, <https://doi.org/10.5802/msia.3>; the locator refers to the arXiv version.
