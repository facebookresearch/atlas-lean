# Quasi-steady-state and Michaelis–Menten reduction of TMDD

Replacing the dissociation constant $K_D$ by $K_{SS} = (k_{\mathrm{off}} + k_{e(RL)}) / k_{\mathrm{on}}$ yields the quasi-steady-state TMDD reduction; under constant total target $R_{\mathrm{tot}} \equiv R_0$, free drug satisfies an exact scalar ODE whose small-capacity limit is parallel linear and Michaelis–Menten elimination.

**Theorem (Gibiansky–Gibiansky–Kakkar–Ma QSS reduction).** Consider the [basic TMDD model](basic-tmdd-model-and-its-conservation-laws.md) with positive rates and steady-state constant $K_{SS} = (k_{\mathrm{off}} + k_{e(RL)}) / k_{\mathrm{on}} > 0$.

**1. (Quasi-steady-state two-state closure.)** Imposing the quasi-steady-state algebraic balance $k_{\mathrm{on}} L R = (k_{\mathrm{off}} + k_{e(RL)}) RL$ yields $RL = R_{\mathrm{tot}} L / (K_{SS} + L)$ and the same unique nonnegative quadratic closure and two-state ODE in $(L_{\mathrm{tot}}, R_{\mathrm{tot}})$ as the [quasi-equilibrium reduction](tmdd-quasi-equilibrium-approximation.md) with $K_D$ replaced by $K_{SS}$.

**2. (Exact scalar free-drug ODE under constant total target.)** Assume in addition that complex internalization matches free-target degradation ($k_{e(RL)} = k_{\mathrm{out}}$) and $R_{\mathrm{tot}}(0) = R_0 := k_{\mathrm{in}}/k_{\mathrm{out}}$. Then $R_{\mathrm{tot}}(t) = R_0$ for all $t \ge 0$, $L_{\mathrm{tot}}(t) = L(t) + R_0 L(t) / (K_{SS} + L(t))$, and free drug $L(t) \ge 0$ satisfies the exact scalar ODE

$$\Bigl(1 + \frac{R_0 K_{SS}}{(K_{SS} + L)^2}\Bigr)\,\frac{dL}{dt} = k_f - k_{e(L)} L - \frac{V_{\max}\,L}{K_m + L}, \qquad V_{\max} = R_0\,k_{e(RL)} = k_{\mathrm{in}}, \qquad K_m = K_{SS}.$$

**Proof sketch.** Equating $k_{\mathrm{on}} L (R_{\mathrm{tot}} - RL)$ to $(k_{\mathrm{off}} + k_{e(RL)}) RL$ and dividing by $k_{\mathrm{on}} > 0$ gives $L(R_{\mathrm{tot}} - RL) = K_{SS} RL$, yielding $RL = R_{\mathrm{tot}} L / (K_{SS} + L)$ and proving (1) identically to the quasi-equilibrium derivation. When $k_{e(RL)} = k_{\mathrm{out}}$, the total-target balance reduces to

$$\frac{dR_{\mathrm{tot}}}{dt} = k_{\mathrm{in}} - k_{\mathrm{out}} R_{\mathrm{tot}},$$

whose equilibrium is $R_0$, so $R_{\mathrm{tot}}(t) = R_0$ for all $t \ge 0$. Substituting $R_{\mathrm{tot}} = R_0$ and $RL = R_0 L / (K_{SS} + L)$ into the total-drug balance $\dot{L}_{\mathrm{tot}} = k_f - k_{e(L)} L - k_{e(RL)} RL$ and applying the chain rule

$$\frac{dL_{\mathrm{tot}}}{dt} = \frac{d}{dL}\Bigl(L + \frac{R_0 L}{K_{SS} + L}\Bigr)\,\frac{dL}{dt} = \Bigl(1 + \frac{R_0 K_{SS}}{(K_{SS} + L)^2}\Bigr)\,\frac{dL}{dt}$$

yields the exact scalar ODE (2) with $V_{\max} = R_0 k_{e(RL)} = k_{\mathrm{in}}$ and $K_m = K_{SS}$.

## Remarks

In the pharmacological Michaelis–Menten approximation (valid in the regime $R_0 K_{SS} / (K_{SS} + L)^2 \ll 1$, such as low target capacity $R_0 \ll K_{SS}$ or saturating drug concentrations $L \gg \sqrt{R_0 K_{SS}}$), the capacity prefactor $1 + R_0 K_{SS}/(K_{SS} + L)^2$ is replaced by $1$, yielding the standard parallel linear-plus-Michaelis–Menten ODE $\dot{L} = k_f - k_{e(L)} L - V_{\max} L / (K_m + L)$.

## Depends on

- [Basic TMDD model and its conservation laws](basic-tmdd-model-and-its-conservation-laws.md)
- [Bounds on total target in the TMDD model](bounds-on-total-target-in-the-tmdd-model.md)
- [Quasi-equilibrium reduction of target-mediated drug disposition](tmdd-quasi-equilibrium-approximation.md)

## Proof depends on

- [Quasi-equilibrium reduction of target-mediated drug disposition](tmdd-quasi-equilibrium-approximation.md)
- [Bounds on total target in the TMDD model](bounds-on-total-target-in-the-tmdd-model.md)

## Sources

- L. Gibiansky, E. Gibiansky, T. Kakkar, and P. Ma, "Approximations of the target-mediated drug disposition model and identifiability of model parameters", *Journal of Pharmacokinetics and Pharmacodynamics* 35(5) (2008), 573–591 (QSS and Michaelis–Menten TMDD approximations), <https://doi.org/10.1007/s10928-008-9102-8>.
- L. A. Peletier and J. Gabrielsson, "Dynamics of target-mediated drug disposition: characteristic profiles and parameter identification", *Journal of Pharmacokinetics and Pharmacodynamics* 39(5) (2012), 429–451, <https://doi.org/10.1007/s10928-012-9260-6>.
