# Uniform error bound for Euler polygons with a spatial Lipschitz constant

Fix $(a,z)$ in an open set $U\subseteq\mathbb R\times\mathbb R^n$. For $r,T>0$, put $B=\{y\in\mathbb R^n:\|y-z\|\le r\}$ and suppose $Q=[a,a+T]\times B\subseteq U$. Let $f:U\to\mathbb R^n$ be continuous on $Q$. Write $M=\max_{(s,y)\in Q}\|f(s,y)\|$ and $b=\min\{T,r/M\}$, with $b=T$ if $M=0$.

Assume that $\|f(t,y)-f(t,w)\|\le L\|y-w\|$ for all $t\in[a,a+T]$ and $y,w\in B$, with $L\ge 0$. On $I=[a,a+b]$ consider the Euler polygons $P_h$ with initial value $z$ at time $a$ and step size $h>0$. Choose $\eta(h)\to 0$ as $h\downarrow 0$ so that

$$
\|f(s,y)-f(t,w)\|\le\eta(h) \quad\text{if } (s,y),(t,w)\in Q,\quad |s-t|\le h,\quad \|y-w\|\le Mh.
$$

Then $P_h$ converges uniformly on $I$ as $h\downarrow 0$ to the solution $x:I\to B$ of $x'=f(t,x)$ with $x(a)=z$, and

$$
\sup_{t\in I}\|P_h(t)-x(t)\|\le b\, e^{Lb}\eta(h).
$$

If also $\|f(s,y)-f(t,y)\|\le L_t|s-t|$ for all $s,t\in[a,a+T]$ and $y\in B$ with one constant $L_t\ge 0$, one may take $\eta(h)=(L_t+LM)h$.

## Depends on

- [Euler polygon of an initial value problem](euler-polygon.md)
- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Uniform continuity of a function on a subset](../../../../../Topology/uniform-spaces/uniform-continuity-real.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md) — uniform convergence on the time interval.

## Proof depends on

- [Weissinger's fixed-point theorem](../weissinger-fixed-point-theorem.md)
- [Confinement and slope bound for Euler polygons](confinement-and-slope-bound-for-euler-polygons.md)
- [Integral equation defect of an Euler polygon](integral-equation-defect-of-an-euler-polygon.md)
- [The Picard operator preserves the closed state ball](picard-operator-preserves-closed-state-ball.md)
- [Factorial comparison of Picard iterates](factorial-comparison-of-picard-iterates.md)
- [Finite Picard-iterate bound from an Euler polygon's defect](finite-picard-iterate-bound-for-euler-polygons.md)

## Expansion

The Picard self-map and factorial comparison give the hypotheses for Weissinger's theorem, and the finite-iterate estimate (2.77), p. 57, bounds the displacement of an Euler polygon by its integral defect. Attach the integral–differential equivalence (2.10)–(2.11), p. 36, to identify the Picard fixed point with the solution of the initial value problem.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, (2.73), p. 56, (2.77)–(2.79) and the time-Lipschitz case immediately following (2.79), p. 57; §2.2, (2.16) and the convention following it, p. 37.

## Related topics

- [First-order convergence of the explicit Euler method](../../../../numerical-analysis/discretization-of-differential-equations/euler-method/explicit-euler-first-order-convergence.md) — the grid-point estimate under a twice continuously differentiable field.
