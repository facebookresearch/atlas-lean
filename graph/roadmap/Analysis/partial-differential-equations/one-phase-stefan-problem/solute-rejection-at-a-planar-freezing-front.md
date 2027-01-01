# Solute rejection at a planar freezing front

Consider a binary melt in $z>0$. Let $C$ denote solute concentration in the liquid (percent by mass) and $C_E$ the eutectic concentration. The primary solid contains no solute. On the branch for this solid, take the freezing temperature to be the linear liquidus

$$
T_L(C)=-\Gamma C,\qquad 0\le C\le C_E,\qquad \Gamma>0.
$$

Initially the melt has uniform concentration $0<C_0<C_E$ and uniform temperature $T_\infty>T_L(C_0)$. From time $t=0$ onwards, hold the wall $z=0$ at a constant temperature $T_B<T_L(C_0)$. For each fixed $t>0$, impose

$$
\lim_{z\to\infty} C(z,t)=C_0,\qquad
\lim_{z\to\infty} T(z,t)=T_\infty,
$$

where $T$ is the temperature. Ignore gravity and surface energy. Heat travels by conduction and solute by diffusion; the density difference between phases drives no flow. The liquid diffusivity of solute is a constant $D>0$.

Let $z=h(t)$ separate solid below from liquid above, with $h(0)=0$. At a time $t>0$ with $h(t)>0$ and speed $h'(t)>0$, write $h^+$ for the liquid side. Assume that $T$ is continuous across the front and that the liquid trace satisfies $0\le C(h^+,t)\le C_E$. Assume also that $C(\cdot,t)$ is differentiable in the liquid near the front and that its gradient has a finite liquid-side trace

$$
G_C(t)=\lim_{z\downarrow h(t)}\partial_z C(z,t).
$$

Impose solute conservation across the moving front and local equilibrium there. In this model the **solute rejection condition** and the accompanying temperature condition are

$$
-D\,G_C(t)=h'(t)C(h^+,t),\qquad
T(h(t),t)=T_L\big(C(h^+,t)\big).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- M. G. Worster, [*Solidification of an alloy from a cooled boundary*](https://www.damtp.cam.ac.uk/user/mgw1/5.pdf), Journal of Fluid Mechanics **167** (1986), §2, pp. 483–485, figure 1(b) and (2.1) for the primary branch; §3, p. 485 for the initial temperature in the equilibrium setting, pp. 485–486, (3.1)–(3.2) for transport and boundary data, and p. 486, (3.4)–(3.5) for the interface conditions. See also §5, p. 490, (5.7) and the flat-front case below it. Here $h'$ denotes the paper's $\dot h$, and $G_C$ denotes the gradient trace in (3.4).
