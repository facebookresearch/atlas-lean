# Arterial pulse-wave reflection coefficient

When a linearized one-dimensional arterial segment terminates in a passive complex load impedance $Z_L(\omega)$, harmonic pressure waves decompose into forward and backward components whose complex reflection coefficient has modulus at most one.

**Theorem.** In the linearized inviscid arterial system of [Moens–Korteweg pulse-wave velocity](moens-korteweg-pulse-wave-velocity.md) on $x \le 0$ with reference area $A_0 > 0$, density $\rho > 0$, wave speed $c_0 > 0$, and characteristic wave impedance $Z_0 = \rho c_0 / A_0 > 0$, express a harmonic pressure–flow solution of frequency $\omega > 0$ as a superposition of forward and backward travelling waves:

$$p(x, t) = \bigl(P_+ e^{-i\omega x/c_0} + P_- e^{i\omega x/c_0}\bigr)e^{i\omega t}, \qquad q(x, t) = \frac{1}{Z_0}\bigl(P_+ e^{-i\omega x/c_0} - P_- e^{i\omega x/c_0}\bigr)e^{i\omega t}.$$

Impose the terminal boundary condition $p(0, t) = Z_L(\omega)\,q(0, t)$ with $Z_L(\omega) \in \mathbb{C}$ satisfying $Z_L(\omega) + Z_0 \ne 0$.

**1. (Reflection coefficient.)** Whenever $P_+ \ne 0$, the complex pressure reflection coefficient $\Gamma(\omega) = P_- / P_+$ equals

$$\Gamma(\omega) = \frac{Z_L(\omega) - Z_0}{Z_L(\omega) + Z_0}.$$

**2. (Passivity bound.)** If $\operatorname{Re} Z_L(\omega) \ge 0$ (in particular, if $Z_L$ is any of the [Windkessel input impedances](windkessel-input-impedance-asymptotics.md)), then $|\Gamma(\omega)| \le 1$, with strict inequality $|\Gamma(\omega)| < 1$ whenever $\operatorname{Re} Z_L(\omega) > 0$, and zero reflection $\Gamma(\omega) = 0$ if and only if $Z_L(\omega) = Z_0$.

**Proof sketch.** Evaluating $p(0, t) = Z_L q(0, t)$ yields $Z_0(P_+ + P_-) = Z_L(P_+ - P_-)$, hence $(Z_L + Z_0) P_- = (Z_L - Z_0) P_+$, proving (1). Writing $Z_L = Z_r + i Z_i$ with $Z_r, Z_i \in \mathbb{R}$, direct expansion gives

$$1 - |\Gamma(\omega)|^2 = \frac{4 Z_0 Z_r}{(Z_r + Z_0)^2 + Z_i^2},$$

which is nonnegative for $Z_r \ge 0$ and strictly positive for $Z_r > 0$ because $Z_0 > 0$, proving (2).

## Depends on

- [Moens–Korteweg pulse-wave velocity](moens-korteweg-pulse-wave-velocity.md)
- [Input-impedance asymptotics of Windkessel models](windkessel-input-impedance-asymptotics.md)

## Proof depends on

- [Moens–Korteweg pulse-wave velocity](moens-korteweg-pulse-wave-velocity.md)
- [Input-impedance asymptotics of Windkessel models](windkessel-input-impedance-asymptotics.md)

## Sources

- N. Westerhof, J.-W. Lankhaar, and B. E. Westerhof, "The arterial Windkessel", *Medical & Biological Engineering & Computing* 47(2) (2009), 131–141 (wave reflection at a Windkessel load), <https://doi.org/10.1007/s11517-008-0359-2>.
- A. Quarteroni and L. Formaggia, "Mathematical modelling and numerical simulation of the cardiovascular system", in *Handbook of Numerical Analysis*, Vol. XII, Elsevier (2004), Section 4 (characteristic impedance and reflection coefficient), <https://doi.org/10.1016/S1570-8659(03)12001-7>.
