# Linear stability and Hopf bifurcation period of the ENSO recharge oscillator

In Jin's recharge-oscillator model for ENSO, the equilibrium loses stability via a Hopf bifurcation when the Bjerknes growth rate crosses the thermocline damping rate under sufficiently strong ocean–atmosphere coupling, producing an interannual oscillation of period $2\pi/\sqrt{F_1 F_2 - \varepsilon_h^2}$.

Consider the [Jin recharge-oscillator model](jin-recharge-oscillator-enso-model.md) $\dot{x} = A x$ for $x = (T_E, h_W)^{\top}$ with $F_1, F_2, \varepsilon_h > 0$ and $R \in \mathbb{R}$, where

$$
A = \begin{pmatrix} R & F_1 \\ -F_2 & -\varepsilon_h \end{pmatrix}.
$$

**Eigenvalues and stability.** The trace and determinant of $A$ are $\operatorname{tr}(A) = R - \varepsilon_h$ and $\det(A) = F_1 F_2 - R\varepsilon_h$, with characteristic roots

$$
\sigma_\pm(R) = \frac{R - \varepsilon_h}{2} \pm \sqrt{\left(\frac{R + \varepsilon_h}{2}\right)^2 - F_1 F_2}.
$$

By [asymptotic stability of linear differential equations](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-differential-equations.md), the origin $(0, 0)$ is asymptotically stable ($\operatorname{Re}\sigma_\pm < 0$) if and only if $R < \varepsilon_h$ and $R\varepsilon_h < F_1 F_2$.

**Hopf bifurcation, period, and phase lead.** Assume $F_1 F_2 > \varepsilon_h^2$. Then at $R = R_c := \varepsilon_h$, $\operatorname{tr}(A) = 0$ and $\det(A) = F_1 F_2 - \varepsilon_h^2 > 0$, so $A$ has a simple pure-imaginary eigenvalue pair $\sigma_\pm(R_c) = \pm i\omega_0$ crossing the imaginary axis transversely,

$$
\left.\frac{d}{dR}\operatorname{Re}\sigma_\pm(R)\right|_{R = R_c} = \frac{1}{2} > 0, \qquad \omega_0 = \sqrt{F_1 F_2 - \varepsilon_h^2} > 0, \qquad P = \frac{2\pi}{\omega_0} = \frac{2\pi}{\sqrt{F_1 F_2 - \varepsilon_h^2}}.
$$

Along the neutral oscillation with $T_E(t) = \cos(\omega_0 t)$, the thermocline depth anomaly is

$$
h_W(t) = -\frac{\omega_0\sin(\omega_0 t) + \varepsilon_h\cos(\omega_0 t)}{F_1},
$$

so $h_W$ leads $T_E$ by phase angle $\pi/2 + \arctan(\varepsilon_h/\omega_0) \in (\pi/2, \pi)$, approaching exact quadrature ($\pi/2$) as $\varepsilon_h \to 0^+$.

## Depends on

- [Jin recharge-oscillator model for ENSO](jin-recharge-oscillator-enso-model.md)
- [Exponential stability of linear differential equations](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-differential-equations.md)

## Proof depends on

- [Jin recharge-oscillator model for ENSO](jin-recharge-oscillator-enso-model.md)
- [Exponential stability of linear differential equations](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-differential-equations.md)

## Sources

- F.-F. Jin, *An equatorial ocean recharge paradigm for ENSO. Part I: Conceptual model*, J. Atmos. Sci. 54(7) (1997), 811–829, Section 2, [DOI:10.1175/1520-0469(1997)054<0811:AEORPF>2.0.CO;2](https://doi.org/10.1175/1520-0469(1997)054<0811:AEORPF>2.0.CO;2).
- H. A. Dijkstra, *Nonlinear Physical Oceanography*, 2nd ed., Springer (2005), Chapter 7, [DOI:10.1007/1-4020-2263-8](https://doi.org/10.1007/1-4020-2263-8).
