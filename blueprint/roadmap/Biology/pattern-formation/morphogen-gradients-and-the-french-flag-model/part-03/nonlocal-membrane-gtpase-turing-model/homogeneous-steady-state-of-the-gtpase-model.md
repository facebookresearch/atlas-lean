# Homogeneous steady state of the GTPase model

This page concerns the non-local reaction–diffusion model of the membrane GTPase cycle on a closed cell membrane. It asks under which parameter conditions the model has a spatially uniform steady state with admissible membrane concentrations.

**Model.** GTPases cycle between an active membrane-bound form $u$, an inactive membrane-bound form $v$ and a cytosolic form $V$. If cytosolic diffusion is much faster than lateral membrane diffusion, $V$ is spatially uniform and fixed by mass conservation, giving the non-local reaction–diffusion system on a closed membrane surface $\Gamma$:

$$
\partial_tu=\Delta_\Gamma u+\gamma f(u,v),\qquad
\partial_tv=d\,\Delta_\Gamma v+\gamma\big(-f(u,v)+q(u+v,v,V[u+v])\big),
$$

$$
f(u,v)=\Big(a_1+(a_3-a_1)\frac{u}{a_2+u}\Big)v-a_4\frac{u}{a_5+u},\qquad
q=a_6V\,(1-(u+v))_+-a_{-6}v,\qquad V[u+v]=V_0-c\int_\Gamma(u+v).
$$

Here $f$ is activation (by GEF and by the GEF–GTPase–effector complex, Michaelis–Menten type) minus GAP-mediated deactivation, $q$ is attachment of cytosolic GTPase onto free membrane sites minus detachment, $d$ is the ratio of lateral diffusion of inactive to active GTPase, $\gamma$ scales system size, and $m=V_0/(c|\Gamma|)$.

**Notation.** The membrane $\Gamma=\partial B$ is the smooth closed boundary of the cytosolic domain $B\subset\mathbb{R}^3$, $|\Gamma|$ is its area, $\Delta_\Gamma$ is the Laplace–Beltrami operator on $\Gamma$ and $c=|B|^{-1}$ is the inverse volume of $B$. Concentrations are scaled by the membrane saturation value, so $1-(u+v)$ is the fraction of free membrane sites, and $(x)_+=\max\{x,0\}$. The constant $V_0$ is fixed by the initial data, $V_0=V(0)+c\int_\Gamma(u+v)(0)$. The dimensionless constants $a_1,\dots,a_5,a_6,a_{-6}>0$ are: $a_1$ and $a_3$ the rates of activation by GEF and by the complex, $a_2$ and $a_5$ the Michaelis–Menten constants of complex formation and of GAP-mediated deactivation, $a_4$ the maximal deactivation rate, and $a_6$, $a_{-6}$ the attachment and detachment coefficients.

**Steady state.** A spatially homogeneous steady state is a constant pair $(u_*,v_*)$ that solves the system. For constant $u+v$ one has $V[u+v]=V_0-c|\Gamma|(u+v)$, so this means $f(u_*,v_*)=0$ and $q_0(u_*,v_*)=0$, where $q_0(u,v)=q(u+v,v,V_0-c|\Gamma|(u+v))$.

**Conditions.** The conditions on the parameters (the source's (3.23)–(3.26)) are:

- (H1) $a_2>a_5$;
- (H2) $4a_2a_4<a_3a_5\min\{m,1\}$;
- (H3) $4a_4a_5a_{-6}<V_0a_2a_3a_6$;
- (H4) $a_1<\min\Big\{\frac{a_3(a_2-a_5)}{2a_2},\ 2^{-8}\frac{a_3^2(a_2-a_5)^2}{a_2^2a_5}\big(\min\{m,1\}\big)^2\Big\}$.

**Proposition.** If (H1)–(H4) hold, there is a spatially homogeneous steady state $(u_*,v_*)$ with $u,v\ge0$, $u+v\le\min\{1,m\}$.

## Expansion

The condition $a_2>a_5$ says the activating complex binds active GTPase more strongly than GAP does, and $a_1\ll a_3$ says complex-mediated activation dominates basal activation.

## Depends on

None.

## Proof depends on

None.

## Sources

- Andreas Rätz, Matthias Röger, "Turing instabilities in a mathematical model for signaling networks", arXiv:1107.1594 (2011), Section 3, Proposition 3.1, <https://doi.org/10.48550/arXiv.1107.1594>.
