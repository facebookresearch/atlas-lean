# Langevin Ion–Molecule Capture Rate Theorem

An ion colliding with a nonpolar polarizable molecule is captured exactly when its impact parameter is below a critical value $b_c\propto v^{-1/2}$, so the capture cross section is proportional to $1/v$ and the capture rate constant $2\pi(q/(4\pi\varepsilon_0))\sqrt{\alpha/\mu}$ is independent of energy and temperature.

Let an ion of charge $q\neq 0$ and a nonpolar molecule of polarizability $\alpha>0$ (SI units) move classically with reduced mass $\mu>0$, relative speed $v>0$ at infinity and impact parameter $b\ge 0$, under the ion–induced-dipole potential

$$
V(r)=-\frac{\alpha q^2}{2(4\pi\varepsilon_0)^2r^4},\qquad r>0 .
$$

Call the collision a capture if the relative distance $r(t)$ reaches $0$ in finite time (equivalently, falls below every fixed radius), and set

$$
b_c(v)=\Big(\frac{4\alpha q^2}{(4\pi\varepsilon_0)^2\mu v^2}\Big)^{1/4}.
$$

**Statement.** (i) For $b<b_c(v)$ the collision is a capture; for $b>b_c(v)$ the trajectory has a positive turning point and escapes to infinity; $b=b_c(v)$ gives orbiting approaching the unstable circular orbit.

(ii) The capture cross section is $\sigma(v)=\pi b_c(v)^2=\frac{2\pi|q|}{4\pi\varepsilon_0\,v}\sqrt{\frac{\alpha}{\mu}}$, and the capture rate coefficient is

$$
k_L=v\,\sigma(v)=\frac{2\pi|q|}{4\pi\varepsilon_0}\sqrt{\frac{\alpha}{\mu}},
$$

independent of $v$. Consequently, for every probability density of relative speeds with finite mean, the averaged rate coefficient $\langle v\sigma(v)\rangle$ equals $k_L$; in particular the Maxwell–Boltzmann thermal capture rate is independent of temperature.

## Context

Langevin capture theory sets the benchmark rate for exothermic ion–molecule reactions in gas-phase, interstellar and plasma chemistry, many of which proceed at the Langevin rate. It is the simplest instance of capture-limited kinetics for barrierless reactions.

## Depends on

- [Pechukas–Light Phase-Space Theory Rate](pechukas-light-phase-space-theory.md)

## Proof depends on

None.

## Expansion

With angular momentum $L=\mu vb$, radial motion is governed by $V_{\mathrm{eff}}(r)=L^2/(2\mu r^2)-C_4r^{-4}$, $C_4=\alpha q^2/(2(4\pi\varepsilon_0)^2)$, whose maximum is $L^4/(16\mu^2C_4)$. Comparing with the energy $\mu v^2/2$ shows that the radial kinetic energy stays positive for all $r$ exactly when $b^4<8C_4/(\mu v^2)=b_c^4$, so the particle falls to $r=0$ in finite time, while for $b>b_c$ there is a turning point at the outer root. The cross section and rate follow by direct computation, and the average over any speed distribution is trivial since $v\sigma(v)$ is constant. Prerequisites include the reduction of central-force motion to one-dimensional radial motion with conserved energy and angular momentum and the finite-time collapse criterion for potentials more singular than $r^{-2}$.

## Sources

- [G. Gioumousis and D. P. Stevenson, Reactions of gaseous molecule ions with gaseous molecules. V. Theory, J. Chem. Phys. 29 (1958) 294–299](https://doi.org/10.1063/1.1744477)
