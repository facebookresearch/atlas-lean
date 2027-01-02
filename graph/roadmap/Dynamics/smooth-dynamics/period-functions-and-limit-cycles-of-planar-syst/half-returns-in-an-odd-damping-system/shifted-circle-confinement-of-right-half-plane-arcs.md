# Shifted-circle confinement of right-half-plane arcs

**Lemma (Teschl, §7.2, proof of Lemma 7.7, p. 217).** Let $(x(t),y(t))$ solve $x'=y-f(x)$, $y'=-x$, where $f$ is differentiable, $f(0)=0$, and $\liminf_{u\to+\infty}f(u)>0$. For a real number $c$, set $D_c(t)=x(t)^2+(y(t)-c)^2$. On a forward arc in $x>0$, choose $c<\inf_{u\ge 0}f(u)$. On a backward arc in $0<x\le b$, where $b>0$, choose $c>\max_{0\le u\le b}f(u)$. In either case, the arc stays in the closed disk centered at $(0,c)$ whose boundary contains its starting point, for as long as the stated restriction on $x$ holds.

**Proof.** Continuity and the positive lower limit at infinity give a finite lower bound for $f$ on $[0,\infty)$; continuity also gives a maximum on $[0,b]$. Differentiating along the solution gives

$$
D_c'(t)=2x(t)(y(t)-f(x(t)))-2(y(t)-c)x(t)=2x(t)(c-f(x(t))).
$$

With the lower center, this derivative is negative in the right half-plane. With the upper center, it is positive in the strip, so $D_c$ decreases as time runs backward. In both cases $D_c$ is bounded above by its value at the start of the arc.

## Depends on

- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md): only the regularity and positive lower limit at infinity are used.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=228), author's preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, condition (iii), p. 216, and the shifted-circle calculation and choices of center in the proof of Lemma 7.7, p. 217.
