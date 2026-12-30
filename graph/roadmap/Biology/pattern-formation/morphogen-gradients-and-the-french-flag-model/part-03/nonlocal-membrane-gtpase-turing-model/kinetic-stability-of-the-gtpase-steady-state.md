# Kinetic stability of the GTPase steady state

This page concerns the spatially uniform steady state of the non-local membrane GTPase model. It asks when this state is stable for the reaction kinetics alone, without diffusion, and which of the two membrane forms then acts as activator and which as substrate.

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

**Kinetic ODE.** For spatially uniform $u,v$ one has $V[u+v]=V_0-c|\Gamma|(u+v)$, so the system reduces to the kinetic ODE $\partial_tu=\gamma f(u,v)$, $\partial_tv=\gamma g_0(u,v)$, with the homogeneous reaction term $g_0(u,v)=-f(u,v)+q_0(u,v)$ and $q_0(u,v)=q(u+v,v,V_0-c|\Gamma|(u+v))$. Its equilibria, the constant pairs $(u_*,v_*)$ with $f=0$ and $q_0=0$, are the spatially homogeneous steady states of the system. An equilibrium $(u_*,v_*)$ is stable when the Jacobian of $(f,g_0)$ there has negative trace and positive determinant, $\partial_uf+\partial_vg_0<0$ and $\partial_uf\,\partial_vg_0-\partial_vf\,\partial_ug_0>0$. It is of activator–substrate-depletion type, with $u$ activator and $v$ substrate, when $\partial_uf>0$, $\partial_vf>0$, $\partial_ug_0<0$ and $\partial_vg_0<0$ there.

**Conditions.** The conditions of [Homogeneous steady state of the GTPase model](homogeneous-steady-state-of-the-gtpase-model.md) (the source's (3.23)–(3.26)) are:

- (H1) $a_2>a_5$;
- (H2) $4a_2a_4<a_3a_5\min\{m,1\}$;
- (H3) $4a_4a_5a_{-6}<V_0a_2a_3a_6$;
- (H4) $a_1<\min\Big\{\frac{a_3(a_2-a_5)}{2a_2},\ 2^{-8}\frac{a_3^2(a_2-a_5)^2}{a_2^2a_5}\big(\min\{m,1\}\big)^2\Big\}$.

**Proposition.** Assume (H1)–(H4), and let $(u_*,v_*)$ be the spatially homogeneous steady state with $u_*,v_*\ge0$, $u_*+v_*\le\min\{1,m\}$ that they provide. If moreover $2a_4(a_2-a_5)<a_3a_5^2$ and $a_{-6}<a_6c|\Gamma||1-m|$, then $(u_*,v_*)$ is a stable equilibrium of the kinetic ODE and is of activator–substrate-depletion type ($u$ activator, $v$ substrate).

## Expansion

Source check: the model and notation sentences, the definitions on this page (stability of the kinetic equilibrium, activator–substrate-depletion type, linear and Turing-type instability), any paraphrase of the source's Remark 3.5, and the equation and proposition locators rest on A. Rätz and M. Röger, arXiv:1107.1594, and have not been checked against a version-identified copy. A good expansion checks each of these clauses against the source at the cited locators and corrects or removes any that the source does not support.

## Depends on

- [Homogeneous steady state of the GTPase model](homogeneous-steady-state-of-the-gtpase-model.md)

## Proof depends on

- [Homogeneous steady state of the GTPase model](homogeneous-steady-state-of-the-gtpase-model.md)

## Sources

- Andreas Rätz, Matthias Röger, "Turing instabilities in a mathematical model for signaling networks", arXiv:1107.1594 (2011), Section 3, Proposition 3.2, <https://doi.org/10.48550/arXiv.1107.1594>.
