# Exit-age law of laminar pipe flow without diffusion

The fastest material in a parabolic pipe flow travels at twice the mean velocity. A tracer pulse therefore starts to emerge after half the nominal residence time, but slow material near the wall has no finite maximum travel time in this model.

Let $R,L,U>0$ be pipe radius, length, and cross-sectional mean axial velocity. Use steady, fully developed Poiseuille flow $u(r)=2U(1-r^2/R^2)$, uniform tracer concentration in an instantaneous inlet pulse, and no axial or transverse diffusion. Let $\tau=L/U$. The flow-weighted exit-time distribution is

$$
F(t)=\begin{cases}0,&t<\tau/2,\\[2pt]1-\tau^2/(4t^2),&t\ge\tau/2.\end{cases}
$$

One version of its density is zero below $\tau/2$ and $E(t)=\tau^2/(2t^3)$ above it; its value at the cutoff is immaterial. Its mean is $\tau$. The zero-speed wall itself carries no flow.

For $t\ge\tau/2$, a streamline has exited by $t$ exactly when $r^2/R^2\le1-\tau/(2t)$. With $s=r^2/R^2$, a ring contributes fraction $2(1-s)\,ds$ of the entering flow. Integrating this weight from $0$ to $1-\tau/(2t)$ gives $F$. Integrating $tE(t)$ gives the stated mean. Uniform *area* weighting would give a different law.

## Expansion

Statement prerequisites:

- [Exit-age distribution of a steady flow](exit-age-distribution.md)
- [Pipe Poiseuille velocity](../../../Physics/fluid-mechanics/pipe-and-channel-flow/laminar-flow-ports/pipe-poiseuille-velocity.md)
- [Mean pipe velocity](../../../Physics/fluid-mechanics/pipe-and-channel-flow/laminar-flow-ports/pipe-mean-velocity-eq.md)

Proof prerequisites:

- [Exit-age distribution of a steady flow](exit-age-distribution.md), for flux rather than area weighting.
- [Pipe Poiseuille velocity](../../../Physics/fluid-mechanics/pipe-and-channel-flow/laminar-flow-ports/pipe-poiseuille-velocity.md) and [mean pipe velocity](../../../Physics/fluid-mechanics/pipe-and-channel-flow/laminar-flow-ports/pipe-mean-velocity-eq.md), for the normalized profile.

## Sources

- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., [Chapter 16, Residence Time Distributions of Chemical Reactors](https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf), §16.4.3, Laminar-Flow Reactor, and Figure 16-9.
