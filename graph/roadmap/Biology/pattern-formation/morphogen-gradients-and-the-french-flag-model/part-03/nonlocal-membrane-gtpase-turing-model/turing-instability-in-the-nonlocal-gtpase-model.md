# Turing instability in the nonlocal GTPase model

This page concerns the non-local membrane GTPase model on a closed cell membrane. It asks whether spatially non-uniform perturbations of the uniform steady state can grow, so that membrane–cytosol coupling forms Turing patterns, and which parameter conditions allow this.

**Model.** GTPases cycle between an active membrane-bound form $u$, an inactive membrane-bound form $v$ and a cytosolic form $V$. If cytosolic diffusion is much faster than lateral membrane diffusion, $V$ is spatially uniform and fixed by mass conservation, giving the non-local reaction–diffusion system on a closed membrane surface $\Gamma$:

$$
\partial_tu=\Delta_\Gamma u+\gamma f(u,v),\qquad
\partial_tv=d\,\Delta_\Gamma v+\gamma\big(-f(u,v)+q(u+v,v,V[u+v])\big),
$$

$$
f(u,v)=\Big(a_1+(a_3-a_1)\frac{u}{a_2+u}\Big)v-a_4\frac{u}{a_5+u},\qquad
q=a_6V\,(1-(u+v))_+-a_{-6}v,\qquad V[u+v]=V_0-c\int_\Gamma(u+v).
$$

Here $f$ is mass-action activation by GEF and by the GEF–GTPase–effector complex (the saturating factor $u/(a_2+u)$ comes from the source's quasi-steady-state reduction of the complex) minus GAP-mediated deactivation of Michaelis–Menten type, $q$ is attachment of cytosolic GTPase onto free membrane sites minus detachment, $d$ is the ratio of lateral diffusion of inactive to active GTPase, $\gamma$ scales system size, and $m=V_0/(c|\Gamma|)$.

**Notation.** The membrane $\Gamma=\partial B$ is the smooth closed boundary of the cytosolic domain $B\subset\mathbb{R}^3$, $|\Gamma|$ is its area, $\Delta_\Gamma$ is the Laplace–Beltrami operator on $\Gamma$ and $c=|B|^{-1}$ is the inverse volume of $B$. Concentrations are scaled by the membrane saturation value, so $1-(u+v)$ is the fraction of free membrane sites, and $(x)_+=\max\{x,0\}$. The constant $V_0$ is fixed by the initial data, $V_0=V(0)+c\int_\Gamma(u+v)(0)$. The dimensionless constants $a_1,\dots,a_5,a_6,a_{-6}$, taken positive here, are: $a_1$ and $a_3$ the rates of activation by GEF and by the complex, $a_2$ and $a_5$ the Michaelis–Menten constants of complex formation and of GAP-mediated deactivation, $a_4$ the rate constant of GAP-mediated deactivation, and $a_6$, $a_{-6}$ the attachment and detachment coefficients.

**Steady state.** A spatially homogeneous steady state is a constant pair $(u_*,v_*)$ that solves the system. For constant $u+v$ one has $V[u+v]=V_0-c|\Gamma|(u+v)$, so this means $f(u_*,v_*)=0$ and $q_0(u_*,v_*)=0$, where $q_0(u,v)=q(u+v,v,V_0-c|\Gamma|(u+v))$.

**Linear instability.** For a perturbation $(\varphi,\psi)$ of $(u_*,v_*)$ the non-local term $V[u+v]$ linearizes to $-c\int_\Gamma(\varphi+\psi)$. The state $(u_*,v_*)$ is linearly unstable for the non-local system when it is linearly stable under spatially homogeneous perturbations but the resulting linearized system at $(u_*,v_*)$ is linearly unstable under spatially heterogeneous perturbations.

**Conditions.** The conditions under which [Homogeneous steady state of the GTPase model](homogeneous-steady-state-of-the-gtpase-model.md) gives the state $(u_*,v_*)$ and [Kinetic stability of the GTPase steady state](kinetic-stability-of-the-gtpase-steady-state.md) gives its kinetic stability (the source's (3.23)–(3.28)) are:

- (H1) $a_2>a_5$;
- (H2) $4a_2a_4<a_3a_5\min\{m,1\}$;
- (H3) $4a_4a_5a_{-6}<V_0a_2a_3a_6$;
- (H4) $a_1<\min\Big\{\frac{a_3(a_2-a_5)}{2a_2},\ 2^{-8}\frac{a_3^2(a_2-a_5)^2}{a_2^2a_5}\big(\min\{m,1\}\big)^2\Big\}$;
- (H5) $2a_4(a_2-a_5)<a_3a_5^2$;
- (H6) $a_{-6}<a_6c|\Gamma||1-m|$.

The further conditions (the source's (3.48)–(3.50)) are:

(T1)

$$
a_1<\min\Big\{\frac{\min\{1,m\}\,a_3}{2a_2(a_3^2+1)},\ \frac{\min\{1,m\}^2a_3(a_2-a_5)}{4a_2(a_2+1)^2(a_3^2+1)}\Big\}
$$

(T2)

$$
d>\frac{2\big(a_3(a_3^2+2)+(a_2+1)(a_3^2+1)(a_6V_0+a_{-6})\big)(a_3^2+2)(a_5+1)^2}{\min\{1,m\}\,a_3^2a_4(a_2-a_5)(a_3^2+1)}
$$

(T3)

$$
d>\frac{4(a_3^2+2)^2(a_5+1)^2\big(a_3^2a_4(a_2-a_5)\min\{1,m\}+4(a_3^2+2)a_6V_0(a_2+1)(a_5+1)^2\big)}{a_3^3(a_3^2+1)a_4^2(a_2-a_5)^2\min\{1,m\}^2}
$$

**Theorem.** Let $(u_*,v_*)$ be the spatially homogeneous steady state with $u_*,v_*\ge0$, $u_*+v_*\le\min\{1,m\}$ given by (H1)–(H4), and assume (H5)–(H6). If in addition (T1)–(T3) hold, then for some $\gamma>0$ the state $(u_*,v_*)$ is linearly unstable for the non-local reaction–diffusion system.

## Expansion

Source check: the model and notation sentences, the definitions on this page (stability of the kinetic equilibrium, activator–substrate-depletion type, linear and Turing-type instability), any paraphrase of the source's Remark 3.5, and the equation and proposition locators rest on A. Rätz and M. Röger, arXiv:1107.1594, and have not been checked against a version-identified copy. A good expansion checks each of these clauses against the source at the cited locators and corrects or removes any that the source does not support.

## Depends on

- [Diffusion-driven instability (Turing 1952)](../../../turing-patterns-and-diffusion-driven-instability/turing-instability.md)
- [Homogeneous steady state of the GTPase model](homogeneous-steady-state-of-the-gtpase-model.md)
- [Kinetic stability of the GTPase steady state](kinetic-stability-of-the-gtpase-steady-state.md)

## Proof depends on

- [Diffusion-driven instability (Turing 1952)](../../../turing-patterns-and-diffusion-driven-instability/turing-instability.md)
- [Homogeneous steady state of the GTPase model](homogeneous-steady-state-of-the-gtpase-model.md)

## Remarks

The source's claims beyond the statement above. The conditions on $d$ and $\gamma$ are the most critical, as a substantially larger lateral diffusion coefficient for inactive GTPase than for active GTPase is required, and the condition on $\gamma$ requires a certain minimal size of the system (Remark 3.5).

## Sources

- Andreas Rätz, Matthias Röger, "Turing instabilities in a mathematical model for signaling networks", arXiv:1107.1594 (2011), Section 3, Theorem 3.4, <https://doi.org/10.48550/arXiv.1107.1594>.
