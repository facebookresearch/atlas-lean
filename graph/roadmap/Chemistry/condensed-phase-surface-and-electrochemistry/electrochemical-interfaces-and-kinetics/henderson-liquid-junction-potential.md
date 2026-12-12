# Planck–Henderson Liquid-Junction Potential

At zero current, integrating the Nernst–Planck equations across a junction between two electrolyte solutions with linearly mixed concentration profiles gives Henderson's closed-form junction potential, which for one binary 1:1 salt at two concentrations reduces to the transference-number formula.

Let ionic species $i=1,\dots,m$ have charge numbers $z_i\in\mathbb{Z}\setminus\{0\}$, diffusion coefficients $D_i>0$ (equivalently mobilities $u_i=D_i/(RT)$), and concentrations $c_i^\alpha,c_i^\beta\ge0$ in solutions $\alpha$ and $\beta$, each electroneutral ($\sum_iz_ic_i^\alpha=\sum_iz_ic_i^\beta=0$) with $Q_\alpha=\sum_iz_i^2u_ic_i^\alpha>0$ and $Q_\beta=\sum_iz_i^2u_ic_i^\beta>0$. Across a junction parametrized by $s\in[0,1]$, assume the Nernst–Planck fluxes $J_i=-D_i\big(c_i'+z_i\frac{F}{RT}c_i\phi'\big)$, zero current $\sum_iz_iJ_i=0$, and Henderson's linear profiles $c_i(s)=c_i^\alpha+s(c_i^\beta-c_i^\alpha)$. Let $P=\sum_iz_iu_i(c_i^\beta-c_i^\alpha)$ and $Q'=Q_\beta-Q_\alpha$. Then the junction potential $E_j=\phi(1)-\phi(0)$ is

$$
E_j=-\frac{RT}{F}\,\frac{P}{Q'}\,\ln\frac{Q_\beta}{Q_\alpha}\quad(Q'\ne0),\qquad E_j=-\frac{RT}{F}\,\frac{P}{Q_\alpha}\quad(Q'=0).
$$

In particular, for a single $1{:}1$ electrolyte with cation and anion mobilities $u_+,u_->0$ at concentrations $c_\alpha\ne c_\beta$, both positive, and transference numbers $t_\pm=u_\pm/(u_++u_-)$,

$$
E_j=(t_+-t_-)\,\frac{RT}{F}\,\ln\frac{c_\alpha}{c_\beta}.
$$

## Context

Liquid-junction potentials limit the accuracy of every potentiometric measurement with a salt bridge; the Henderson formula is the standard estimate, and for a single binary salt it coincides with Planck's original result.

## Depends on

None.

## Proof depends on

None.

## Expansion

Zero current gives $\sum_iz_iD_ic_i'+\frac{F}{RT}\phi'\sum_iz_i^2D_ic_i=0$, so $\phi'(s)=-\frac{RT}{F}\frac{\sum_iz_iu_ic_i'(s)}{\sum_iz_i^2u_ic_i(s)}$ after dividing numerator and denominator by $RT$. With linear profiles the numerator is the constant $P$ and the denominator is $Q_\alpha+sQ'$, which is positive on $[0,1]$ as a convex combination of $Q_\alpha,Q_\beta>0$. Integrating $\int_0^1ds/(Q_\alpha+sQ')=\ln(Q_\beta/Q_\alpha)/Q'$ (or $1/Q_\alpha$ when $Q'=0$) gives $E_j$. For the binary case $P=(u_+-u_-)(c_\beta-c_\alpha)$, $Q'=(u_++u_-)(c_\beta-c_\alpha)$ and $Q_\beta/Q_\alpha=c_\beta/c_\alpha$, which gives the transference-number formula. The foundational step left as a hypothesis is the linear-mixing ansatz, which is a constitutive assumption rather than a solution of the time-dependent Nernst–Planck system; electroneutrality along the junction follows from it automatically.

## Sources

- [M. Planck, Ueber die Potentialdifferenz zwischen zwei verdünnten Lösungen binärer Elektrolyte, Ann. Phys. 276 (1890) 161–186](https://doi.org/10.1002/andp.18902760802)
