# Bjerknes's baroclinic circulation theorem

For an inviscid fluid observed in a uniformly rotating frame, the circulation around a closed material loop changes at a rate equal to the solenoidal (baroclinic) integral minus $2\Omega$ times the rate of change of the area of the loop's projection onto the equatorial plane.

## Statement

Let the reference frame rotate with constant angular velocity $\boldsymbol{\Omega}\in\mathbb{R}^3\setminus\{\mathbf{0}\}$ relative to an inertial frame, and put $\Omega=|\boldsymbol{\Omega}|$ and $\hat{\boldsymbol{\Omega}}=\boldsymbol{\Omega}/\Omega$; the equatorial plane is any plane orthogonal to $\boldsymbol{\Omega}$. Let $V\subseteq\mathbb{R}^3$ be open and $J\subseteq\mathbb{R}$ an open interval. Let the relative velocity $\mathbf{u}\in C^1(V\times J;\mathbb{R}^3)$, the pressure $p\in C^1(V\times J)$, the density $\rho\in C^1(V\times J;(0,\infty))$ and a body-force potential $\Phi\in C^1(V\times J)$ (gravitational plus centrifugal potential) satisfy the inviscid momentum equation of the rotating frame,

$$
\frac{\partial\mathbf{u}}{\partial t}+(\mathbf{u}\cdot\nabla)\mathbf{u}+2\boldsymbol{\Omega}\times\mathbf{u}=-\frac{1}{\rho}\nabla p-\nabla\Phi\quad\text{in }V\times J.
$$

Fix $t_0\in J$ and let $\mathbf{X}(\mathbf{a},t)$ be the flow map of $\mathbf{u}$, so that $\partial_t\mathbf{X}(\mathbf{a},t)=\mathbf{u}(\mathbf{X}(\mathbf{a},t),t)$ and $\mathbf{X}(\mathbf{a},t_0)=\mathbf{a}$. Let $\boldsymbol{\gamma}_0\colon[0,1]\to V$ be a $C^1$ curve with $\boldsymbol{\gamma}_0(0)=\boldsymbol{\gamma}_0(1)$, and let $J'\subseteq J$ be an open interval containing $t_0$ such that the material loop $\boldsymbol{\gamma}_t(s)=\mathbf{X}(\boldsymbol{\gamma}_0(s),t)$ is defined and lies in $V$ for all $s\in[0,1]$ and $t\in J'$. Define the relative circulation $C$ and the signed area $A_e$ of the projection of the loop onto the equatorial plane by

$$
C(t)=\oint_{\boldsymbol{\gamma}_t}\mathbf{u}(\cdot,t)\cdot d\mathbf{x},\qquad A_e(t)=\frac{1}{2}\,\hat{\boldsymbol{\Omega}}\cdot\oint_{\boldsymbol{\gamma}_t}\mathbf{x}\times d\mathbf{x}.
$$

Then $C$ and $A_e$ are continuously differentiable on $J'$ and

$$
\frac{dC}{dt}=-\oint_{\boldsymbol{\gamma}_t}\frac{1}{\rho}\nabla p\cdot d\mathbf{x}-2\Omega\,\frac{dA_e}{dt}\qquad(t\in J').
$$

If moreover, at some $t\in J'$, $p(\cdot,t)\in C^2(V)$ and $\boldsymbol{\gamma}_t$ is the positively oriented boundary of a piecewise $C^1$ oriented surface $S_t\subset V$ with unit normal $\mathbf{n}$, then the solenoidal term equals

$$
-\oint_{\boldsymbol{\gamma}_t}\frac{1}{\rho}\nabla p\cdot d\mathbf{x}=\iint_{S_t}\frac{\nabla\rho\times\nabla p}{\rho^2}\cdot\mathbf{n}\,dS.
$$

In particular, if the fluid is barotropic ($\rho=F(p)$ for a positive continuous function $F$), the solenoidal term vanishes and the absolute circulation $C+2\Omega A_e$ is constant in time. The identity follows from $\frac{d}{dt}\oint_{\boldsymbol{\gamma}_t}\mathbf{u}\cdot d\mathbf{x}=\oint_{\boldsymbol{\gamma}_t}\frac{D\mathbf{u}}{Dt}\cdot d\mathbf{x}$, the vanishing of loop integrals of gradients, and $\frac{d}{dt}\frac{1}{2}\oint_{\boldsymbol{\gamma}_t}\mathbf{x}\times d\mathbf{x}=\oint_{\boldsymbol{\gamma}_t}\mathbf{u}\times d\mathbf{x}$, which gives $2\Omega\,\frac{dA_e}{dt}=\oint_{\boldsymbol{\gamma}_t}(2\boldsymbol{\Omega}\times\mathbf{u})\cdot d\mathbf{x}$.

## Depends on

- [Kelvin's circulation theorem](../../../Physics/fluid-mechanics/rotational-fluid-motion/kelvin-s-circulation-theorem.md)

## Proof depends on

- [Kelvin's circulation theorem](../../../Physics/fluid-mechanics/rotational-fluid-motion/kelvin-s-circulation-theorem.md)

## Sources

- V. Bjerknes, *Über einen hydrodynamischen Fundamentalsatz und seine Anwendung besonders auf die Mechanik der Atmosphäre und des Weltmeeres*, Kongliga Svenska Vetenskaps-Akademiens Handlingar 31 (1898).
- J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic Press (2013).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics: Fundamentals and Large-Scale Circulation*, 2nd ed., Cambridge University Press (2017).
