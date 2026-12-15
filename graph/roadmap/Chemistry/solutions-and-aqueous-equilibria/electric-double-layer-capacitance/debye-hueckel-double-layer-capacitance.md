# Debye–Hückel capacitance of a diffuse double layer

In the linearized (Debye–Hückel) model of the diffuse layer next to a planar electrode, the bounded potential is $\psi_De^{-x/\ell}$, the diffuse charge per unit area is $-\varepsilon\psi_D/\ell$, and the differential capacitance per unit area is $\varepsilon/\ell$: a parallel-plate capacitor of width $\ell$.

Let $\ell>0$ be the screening length and let $\varepsilon$ and $\psi_D$ be real numbers. Physically $\varepsilon>0$ is the permittivity of the electrolyte, $\psi_D$ is the voltage across the diffuse layer, and for a dilute electrolyte $\ell$ is its [Debye length](debye-length.md) $\lambda_D$. The electrolyte occupies the half-line $x\ge0$. Let $\psi,\psi',\rho:\mathbb R\to\mathbb R$ satisfy:

1. $\psi(0)=\psi_D$, and there is an $M$ with $|\psi(x)|\le M$ for all $x\ge0$;
2. at every $x\ge0$, $\psi$ has derivative $\psi'(x)$ and $\psi'$ has derivative $\psi(x)/\ell^2$, both taken within $[0,\infty)$ (one-sided at $x=0$): the linearized Poisson–Boltzmann equation $\psi''=\psi/\ell^2$;
3. $\rho(x)=-\varepsilon\,\psi''(x)$ for $x\ge0$, where $\psi''(x)$ is the derivative of $\psi'$ within $[0,\infty)$ (Poisson's equation).

Then:

- $\psi(x)=\psi_De^{-x/\ell}$ for every $x\ge0$, the [diffuse potential](diffuse-potential.md);
- the diffuse charge per unit area is $q=\int_0^\infty\rho\,dx=-\varepsilon\psi_D/\ell$, the negative of the electrode's [surface charge density](surface-charge-density.md) $\sigma=\varepsilon\psi_D/\ell$;
- the diffuse charge of the bounded profiles as a function of the surface voltage, $v\mapsto\int_0^\infty\rho_v\,dx$ with $\rho_v$ the [diffuse charge density](diffuse-charge-density.md) of $ve^{-x/\ell}$, has derivative $-\varepsilon/\ell$ at $v=\psi_D$, so the differential capacitance $C_D=-dq/d\psi_D$ is the [Debye capacitance](debye-capacitance.md) $\varepsilon/\ell$.

No bound on $\psi'$ is assumed, and the conclusions hold for every real $\varepsilon$ and $\psi_D$. The linearization is physically valid for $|z_ie\psi_D|\ll k_BT$ for every ion species, with $z_i$ its signed charge number, $e$ the elementary charge, $k_B$ the Boltzmann constant and $T$ the temperature; the exponential profile and the constant capacitance are exact only for the linearized equation.

## Context

Graduate electrochemistry. Electric double-layer capacitors, including the conductive metal–organic framework electrodes studied by Dincă's group and others, store charge in such layers; this linear model is the small-voltage limit of the Gouy–Chapman model.

## Expansion

With $V=\psi$ and $I=-\psi'$, $(V,I)$ is a [steady state of the passive cable](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-steady-state.md) with $r_i=1$, $r_m=\ell^2$ on $[0,\infty)$; the [half-line lemma](../../../Biology/mathematical-neuroscience/membranes-excitability-and-single-neurons/nernst-potential-and-the-steady-state-cable-equa/eq-exp-of-bounded.md) gives $\psi=\psi_De^{-x/\ell}$ for bounded $\psi$. Then $\rho=-\varepsilon\psi_De^{-x/\ell}/\ell^2$ integrates to $q=-\varepsilon\psi_D/\ell$, and differentiating in $\psi_D$ gives $C_D$ (Lecture 25, Eqs. (5)–(6)).

## Remarks

Bazant (Lecture 25, §§1–1.1, Eqs. (5)–(6)) considers a planar diffuse layer in a dilute electrolyte at quasi-equilibrium, with constant permittivity $\varepsilon>0$ and temperature $T>0$. Let $c_0>0$ be the bulk salt number concentration and $\nu_i c_0$ the bulk number concentration of ion $i$, both in m$^{-3}$. The model treats the bulk as neutral, $\sum_i z_i\nu_i c_0=0$, and linearizes the Boltzmann factors for $|z_i e\psi_D|\ll k_BT$ for each ion. With at least one charged species present at positive concentration, the screening length is the positive root in Eq. (5), and Eq. (6) gives the differential capacitance per unit area:

$$
\lambda_D^2=\frac{\varepsilon k_BT}{\sum_i (z_i e)^2\nu_i c_0},
\qquad C_D^{\mathrm{DH}}=\frac{\varepsilon}{\lambda_D}.
$$

Here $\ell=\lambda_D$ is in metres and $C_D^{\mathrm{DH}}$ is in F m$^{-2}$. The theorem above allows an independent $\ell>0$ and any real $\varepsilon$; that generality is not a physical claim about electrolytes.

## Sources

- M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014, lecture notes, Lecture 25: Diffuse double layer structure, Sec. 1 and Sec. 1.1, Eqs. (2)–(6) (Eq. (5): $\lambda_D^2=\varepsilon k_BT/\sum_i(z_ie)^2\nu_ic_0$ for general species $i$ with bulk concentrations $\nu_ic_0$; Eq. (6): $C_D^{DH}=\varepsilon/\lambda_D$). [Lecture PDF](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec25.pdf); [course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/)
