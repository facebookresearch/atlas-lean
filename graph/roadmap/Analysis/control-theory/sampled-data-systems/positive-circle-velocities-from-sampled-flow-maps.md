# Positive circle velocities from sampled flow maps

Suppose the entire **forward characteristic map** at time one is observed for a putative autonomous transport equation $u_t+v(x)u_x=0$ on $\mathbb T=\mathbb R/\mathbb Z$. The velocity sought is continuous, periodic and strictly positive. The datum $F$ is an orientation-preserving $C^1$ circle diffeomorphism, specified modulo whole turns, not a chosen displacement on the line. Define

$$D(F)=\sup_{n\in\mathbb Z,\ x\in\mathbb T}(F^n)'(x).$$

The derivative is that of any increasing lift; the zero iterate contributes one. Then $F$ is realizable **if and only if** $D(F)<\infty$. When finite, this number is the exact **minimum** of $\max v/\min v$ over all realizing velocities. One optimally proportioned speed profile, before choosing its overall scale, is

$$V(x)=\sup_{n\in\mathbb Z}\frac{1}{(F^n)'(x)}.$$

In particular this supremum is continuous, although no equicontinuity of the derivatives is assumed.

Here are all the speeds. Normalize $\rho_0=V^{-1}/\int_0^1 V^{-1}$, put $H_0(x)=\int_0^x\rho_0(s)ds$ on the real line and let $\alpha\in[0,1)$ be the angle of $F$ in this coordinate: $H_0 F H_0^{-1}=R_\alpha$ on the circle, where $R_\alpha(y)=y+\alpha\bmod1$. Then

$$v(x)=\frac{\omega}{\rho_0(x)g(H_0(x))},\qquad \omega=\alpha+k>0,\quad k\in\mathbb Z.$$

Here $g$ is any positive continuous one-periodic function of mean one satisfying $g(y+\alpha)=g(y)$. For irrational $\alpha$, only $g=1$ is possible. For $\alpha=p/q$ in lowest terms $g$ is arbitrary of period $1/q$ and mean one. In particular a realizable map with a fixed point must be the identity. For the identity, any positive continuous velocity shape is allowed, scaled to make its number of turns per unit time a positive integer.

**Second observation.** Let $F,G$ be the observed maps at times $1,\tau$ respectively, where $\tau>0$ is irrational and both maps are orientation-preserving $C^1$ diffeomorphisms. They come from the same strictly positive autonomous velocity exactly under the following test:

1. At least one map $J$ passes the bounded-iterate test and has irrational rotation angle.
2. $F$ and $G$ commute. In the normalized coordinate $H_J$ constructed above from $J$, both maps are then rotations; denote the respective angles by $\alpha,\beta$ modulo one.
3. There is a positive real $\omega$ with $\omega\equiv\alpha\pmod1$ and $\tau\omega\equiv\beta\pmod1$.

There is at most one such $\omega$, and in this case the velocity itself is unique: $v(x)=\omega/H_J'(x)$. This is an exact compatibility test for whole maps, not a noise stability estimate or an inference from two point trajectories.

## Depends on

- [Rotation number of a lift](../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/has-rotation-number.md): a lift $f$ satisfies $f(x+1)=f(x)+1$. For any increasing degree-one conjugacy lift $H$ with $H(f(x))=H(x)+a$, iteration shows $(f^n(x)-x)/n\to a$, since $H(x)-x$ is bounded. Changing the lift changes $a$ by an integer, so its class and its representative $\alpha\in[0,1)$ do not depend on which rotation coordinate is used.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): for positive continuous $v$ let $P=\int_0^1v^{-1}dx$, $\omega=1/P$ and $H(x)=\omega\int_0^x v^{-1}ds$. This is a $C^1$ increasing lift with positive derivative and $C^1$ inverse. The characteristic ODE is $\dot x=v(x)$. Differentiating $H(x(t))$ shows that every solution has $H(x(t))=H(x(0))+\omega t$ on the line. Conversely this formula gives a global solution, unique even without a Lipschitz assumption on $v$. Hence its circle flow $\Phi_t$ is conjugate to $R_{\omega t}$. The transport solution for $C^1$ initial data is its pullback by $\Phi_{-t}$; the observed map in the statement is $\Phi_t$, not that inverse. Differentiating $H(\Phi_n x)=H(x)+n\omega$ in lifts yields $(F^n)'(x)=v(F^nx)/v(x)$ when $F=\Phi_1$. Thus $D(F)\le\max v/\min v$ is necessary. Also the normalized density $\rho=H'$ satisfies $\rho(Fx)F'(x)=\rho(x)$ and has integral one.
- [Periodic orbits in circle order](../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/periodic-orbits-in-circle-order.md): assume now $D=D(F)<\infty$. Derivatives of all iterates are between $D^{-1}$ and $D$, using the bound on inverse iterates at the image points. First construct a rotation coordinate without asserting differentiability. For a lift $f$ define

$$K_N(x)=\frac1N\sum_{j=0}^{N-1}(f^j(x)-f^j(0)).$$

Each $K_N$ is an increasing degree-one lift, fixes zero and has the same two-sided slope bounds. There is a uniformly convergent subsequence on $[0,1]$: extract a diagonal subsequence on the rational points, and use the common Lipschitz bound on a finite rational net to obtain uniform Cauchy convergence. The limit $K$, extended periodically in its displacement, is a bi-Lipschitz increasing conjugating coordinate. Indeed the difference between $K_N(f(x))-K_N(f(y))$ and $K_N(x)-K_N(y)$ is $[f^N(x)-f^N(y)-(x-y)]/N$, which tends to zero by the slope bounds. Consequently $K(f(x))-K(x)$ is independent of $x$. If the rotation angle is rational $p/q$, conjugacy proves $F^q=I$ everywhere, not merely on a periodic orbit. If it is irrational, every two-sided orbit is dense: arbitrarily small nonzero residues of integer multiples of an irrational angle exist by the pigeonhole principle. Integer multiples of such a small positive residue form a net of that mesh before crossing one. Translating the net and conjugating back gives density in every orbit.
- [Fibres of the irrational rotation coordinate](../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/irrational-rotation-fibres.md): we still need a **continuous derivative** for a rotation coordinate. The bounded function $V$ in the statement takes values in $[1,D]$ and is lower semicontinuous, as the supremum of continuous functions. The chain rule, with an index shift over all integers, gives $V(Fx)=F'(x)V(x)$. In the rational case it is a maximum of just $q$ continuous functions, so it is continuous. In the irrational case put $h=\log V$ and $M=\sup h$. For every $\epsilon>0$ the set $O=\{h>M-\epsilon\}$ is nonempty and open. For any $x$ some integer $j$ has $F^jx\in O$; a neighborhood of $x$ maps into $O$ under $F^j$. On this neighborhood use $h(y)=h(F^jy)-\log (F^j)'(y)$. The first term has oscillation at most $\epsilon$, and by shrinking the neighborhood the second has oscillation at most $\epsilon$ by continuity. This proves continuity at every $x$. Thus $\rho_0$ is a continuous positive normalized density with $\rho_0(Fx)F'(x)=\rho_0(x)$. Integration shows $H_0(f(x))-H_0(x)$ is constant, and its angle agrees with that obtained using $K$, by the lift displacement limit. This proves the required differentiable rotation coordinate rather than assuming a Denjoy or Herman linearization theorem.

Every positive normalized continuous invariant density is $\rho_0(x)g(H_0(x))$: divide by $\rho_0$ and use its coordinate. Invariance becomes $g(y+\alpha)=g(y)$ and unit mass becomes $\int_0^1g(y)dy=1$. Conversely each such density gives a coordinate $H$ in which $F$ rotates by the same angle; indeed $H(f(x))-H(x)$ has derivative zero and its value modulo one is fixed by the rotation number. The travel-time formula therefore gives exactly the listed speeds, including all the full-turn aliases. For the rational angle, invariance under $p/q$ is equivalently invariance under $1/q$ by coprimality; for the irrational angle density of each orbit makes a continuous invariant $g$ constant. With $g=1$ each admissible $\omega$ gives a positive multiple of $V$. Its speed ratio is at most $D$ since $1\le V\le D$. The necessary lower bound proved above shows its ratio is exactly $D$, even if no individual iterate realizes the supremum. When $F=I$, $D=V=1$, $\alpha=0$, giving the stated identity case.

Finally a realizing flow must commute at the two times. Its two rotation angles are $\omega$ and $\tau\omega$ modulo one; both cannot be rational because $\omega>0$ and $\tau$ is irrational. Each sampled map satisfies the one-time criterion by applying it to the speed rescaled by the sampling time. For a map $J$ with irrational angle the normalized invariant density is unique, so a realizing flow must use $H'_J$ as its normalized reciprocal speed. Conversely, in $H_J$ coordinates a map commuting with the irrational rotation is a rotation: its displacement in the circle group is a continuous function invariant under that rotation and hence is constant. Thus the angles in the test are defined and its two congruences give exactly the required characteristic maps for speed $\omega/H_J'$. Any two possible frequencies differ by an integer $k$ with $\tau k\in\mathbb Z$, so $k=0$. If both maps have irrational angles, the normalized invariant density is the same in either coordinate: the commuting rotation preserves it, and uniqueness applies to either map.

## Related topics

- [Denjoy distortion and wandering intervals](../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/denjoy-distortion.md): topological rotation coordinates can be studied by distortion and wandering intervals. The inverse velocity test needs a continuously differentiable coordinate with positive derivative, constructed here.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=37), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.1, (2.1.1)–(2.1.2), printed p. 27, for the transport equation and the ODE of its characteristics. The circle realization criterion, classification of velocities and full-turn aliases, optimal speed ratio and two-snapshot compatibility test are deductions here.
