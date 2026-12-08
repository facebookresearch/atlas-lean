# Entrainment map of a forced circadian oscillator

The entrainment map of a circadian oscillator forced by a 24-hour light–dark cycle approximates the phase of light at successive crossings of a fixed section of phase space. The source uses its stable fixed points to estimate phases of one-to-one entrainment.

**Definition.** Let $\dot u=F\bigl(u,f(t)\bigr)$, $u\in\mathbb R^n$, be a circadian oscillator model forced by a light stimulus $f$ for an $N{:}(24-N)$ light–dark cycle: $f$ is smooth, $24$-periodic and $[0,1]$-valued, and for some $\delta>0$ with $2\delta<N$ and $2\delta<24-N$ it equals the rectangular wave on the light plateau and the dark plateau, that is, $f(t)=1$ when the phase of $t$ (its hours after light onset, in $[0,24)$) lies in $[\delta,N-\delta]$, and $f(t)=0$ when it lies in $[N+\delta,24-\delta]$. Suppose the forced model has an LD-entrained periodic solution, and choose a Poincaré section $\mathcal P$, a piece of a hyperplane $u_i=c$ crossed in a prescribed direction, that this solution crosses at exactly one point $u^*$ per period. For $x\in[0,24]$, start the model at the state $u^*$ at a time $x$ hours after the most recent onset of light, and let $\rho(x)>0$ be the time until this trajectory next crosses $\mathcal P$ (supposing that it does). The *entrainment map* is

$$\Pi(x)=\bigl(x+\rho(x)\bigr)\bmod 24,\qquad\text{that is}\qquad \Pi(x)=x+\rho(x)-24k\ \ \text{when}\ \ 24k<x+\rho(x)<24(k+1),\ k=0,1,2,\dots,$$

on the periodic domain $[0,24]$ with $0$ and $24$ identified. Every evaluation of $\Pi$ starts from the same state $u^*$, so the iteration $x_{j+1}=\Pi(x_j)$ approximates, as the source explains, the phase of light at successive crossings of $\mathcal P$ by one trajectory. A fixed point $x_s=\Pi(x_s)$ at which $\Pi$ is differentiable with $|\Pi'(x_s)|<1$ is a *stable fixed point*; the source reads it as the phase of locking of a one-to-one entrained solution.

## Remarks

**The source's claims beyond the statement above.** Diekman and Bose write: "for each $x$, we start with an initial condition that lies on the intersection of $P$ and the LD-entrained solution", the ensuing trajectory "will lie close to the LD-entrained solution for a finite amount of time", and it crosses $P$ "in a neighborhood of the crossing point of the entrained solution" (Materials and Methods, "The Entrainment Map $\Pi(x)$").

## Sources

- C. O. Diekman and A. Bose, "Entrainment Maps", *Journal of Biological Rhythms* 31(6) (2016) 598–616, <https://doi.org/10.1177/0748730416662965>; published version, author-hosted copy at <https://web.njit.edu/~diekman/papers/DiekmanBose_JBR_2016.pdf>: Introduction (iterated maps, Eq. (1)); Materials and Methods, the light stimulus $f(t)$ and its smooth rectangular approximation, "The Entrainment Map $\Pi(x)$" (Poincaré section, the definitions of $x$, $\rho(x)$ and $\Pi(x)=\rho(x)+x\bmod24$ with the cases $k=0,1,2,\dots$, the periodic domain, the stable-fixed-point conditions and their meaning).
