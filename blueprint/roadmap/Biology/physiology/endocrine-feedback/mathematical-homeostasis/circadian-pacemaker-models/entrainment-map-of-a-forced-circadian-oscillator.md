# Entrainment map of a forced circadian oscillator

The entrainment map of a circadian oscillator forced by a 24-hour light–dark cycle approximates the phase of light at successive crossings of a fixed section of phase space. The source uses its stable fixed points to estimate phases of one-to-one entrainment.

**Definition.** Let $\dot u=F\bigl(u,f(t)\bigr)$, $u\in\mathbb R^n$, be a circadian oscillator model forced by a light stimulus $f(t)\in[0,1]$, with $f\equiv0$ in darkness, $f\equiv1$ in light, and, for an $N{:}(24-N)$ light–dark cycle, $f$ a $24$-hour periodic smooth approximation of the rectangular wave equal to $1$ for $N$ hours and $0$ for $24-N$ hours. Suppose the forced model has an LD-entrained periodic solution, and choose a Poincaré section $\mathcal P$, a piece of a hyperplane $u_i=c$ crossed in a prescribed direction, that this solution crosses at exactly one point $u^*$ per period. For $x\in[0,24]$, start the model at the state $u^*$ at a time $x$ hours after the most recent onset of light, and let $\rho(x)>0$ be the time until this trajectory next crosses $\mathcal P$ (supposing that it does). The *entrainment map* is

$$\Pi(x)=\bigl(x+\rho(x)\bigr)\bmod 24,\qquad\text{that is}\qquad \Pi(x)=x+\rho(x)-24k\ \ \text{when}\ \ 24k<x+\rho(x)<24(k+1),\ k=0,1,2,\dots,$$

on the periodic domain $[0,24]$ with $0$ and $24$ identified. Every evaluation of $\Pi$ starts from the same state $u^*$; the iteration $x_{j+1}=\Pi(x_j)$ therefore only approximates the phase of light at successive crossings of $\mathcal P$ by one trajectory, whose later crossings lie near $u^*$ but not at it. If $\Pi$ is differentiable at a fixed point $x_s=\Pi(x_s)$ and $|\Pi'(x_s)|<1$, then $x_s$ is a *stable fixed point* of this approximate map. The source reads such a point as a phase of one-to-one entrainment; an exact correspondence with an entrained trajectory is not asserted for every fixed point of the approximate map.

## Context

The map is one-dimensional whatever the dimension of the model, which lets it be computed for high-dimensional clock models and used to find the range of entrainment and the time to entrain, and, unlike a phase response curve, it applies to photoperiods with long stretches of both light and dark. The map is computed numerically from simulations; the properties of $\rho$ the source describes, such as continuity and periodicity at the endpoints, are stated for its models.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The starting state and the approximate character of the iteration are the source's: "for each $x$, we start with an initial condition that lies on the intersection of $P$ and the LD-entrained solution", and the ensuing trajectory "will lie close to the LD-entrained solution for a finite amount of time" and crosses $P$ "in a neighborhood of the crossing point of the entrained solution". The uniqueness of the crossing point $u^*$, the existence of the return time, and the differentiability of $\Pi$ at $x_s$ are this page's assumptions; the source states continuity of $\rho$ and $\Pi$ only.

## Sources

- C. O. Diekman and A. Bose, "Entrainment Maps", *Journal of Biological Rhythms* 31(6) (2016) 598–616, <https://doi.org/10.1177/0748730416662965>; published article read in its PDF at <https://web.njit.edu/~diekman/papers/DiekmanBose_JBR_2016.pdf>: Introduction (iterated maps, Eq. (1)); Materials and Methods, the light stimulus $f(t)$ and its smooth rectangular approximation, "The Entrainment Map $\Pi(x)$" (Poincaré section, the definitions of $x$, $\rho(x)$ and $\Pi(x)=\rho(x)+x\bmod24$ with the cases $k=0,1,2,\dots$, the periodic domain, the stable-fixed-point conditions and their meaning).
