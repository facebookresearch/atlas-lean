# Speed of sound in an ideal gas

Small adiabatic disturbances of a uniform ideal gas at rest obey the one-dimensional wave equation with speed $c = \sqrt{\gamma p_0/\rho_0} = \sqrt{\gamma RT_0/M}$, where $\gamma = C_p/C_v$ is constant and $M$ is the molar mass.

Model: inviscid, non-conducting gas in one dimension with density $\rho$, velocity $u$, pressure $p$: $\rho_t + (\rho u)_x = 0$, $\rho(u_t+uu_x) = -p_x$, and the reversible adiabatic relation $p\rho^{-\gamma} = p_0\rho_0^{-\gamma}$ of [the ideal-gas adiabat](../../../Chemistry/chemical-thermodynamics/first-law-of-thermodynamics-for-the-ideal-gas/adiabatic-invariant-p-v.md) (here $V\propto1/\rho$), with $\gamma>1$, $p_0,\rho_0>0$ and $p_0 = \rho_0RT_0/M$. Write $\rho = \rho_0+\rho_1$, $p = p_0+p_1$ and keep terms of first order in $(\rho_1,p_1,u)$. The linearised system

$$\partial_t\rho_1+\rho_0\partial_xu = 0,\qquad \rho_0\partial_tu = -\partial_xp_1,\qquad p_1 = c^2\rho_1,\qquad c^2 = \frac{\gamma p_0}{\rho_0} = \frac{\gamma RT_0}{M},$$

implies that each $C^2$ solution component $\rho_1$, $p_1$, $u$ satisfies $f_{tt} = c^2f_{xx}$. For a wave travelling toward $+x$, $p_1 = \rho_0cu$. At fixed temperature $c$ does not depend on $p_0$; an isothermal law $p\propto\rho$ would give the smaller speed $\sqrt{p_0/\rho_0}$.

## Depends on

- [Pressure–volume invariant of a reversible adiabat](../../../Chemistry/chemical-thermodynamics/first-law-of-thermodynamics-for-the-ideal-gas/adiabatic-invariant-p-v.md)

## Proof depends on

- [Pressure–volume invariant of a reversible adiabat](../../../Chemistry/chemical-thermodynamics/first-law-of-thermodynamics-for-the-ideal-gas/adiabatic-invariant-p-v.md)

## Expansion

Differentiate $p = p_0(\rho/\rho_0)^\gamma$ at $\rho_0$ to get $c^2 = \gamma p_0/\rho_0$. Differentiate the linearised continuity equation in $t$ and the momentum equation in $x$, and eliminate the mixed derivative of $u$. A right-moving solution is a function of $x-ct$, and the momentum equation then gives $p_1 = \rho_0cu$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 47-3 to 47-5: [Chapter 47](https://www.feynmanlectures.caltech.edu/I_47.html).
