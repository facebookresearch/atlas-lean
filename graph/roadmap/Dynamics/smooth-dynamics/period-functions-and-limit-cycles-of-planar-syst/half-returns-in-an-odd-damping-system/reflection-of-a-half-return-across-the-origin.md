# Reflection of a half-return across the origin

**Lemma (Teschl, §7.2, p. 217 and proof of Theorem 7.8, p. 219).** Let $f:\mathbb R\to\mathbb R$ be differentiable and odd. Suppose a solution of $\dot x=y-f(x)$, $\dot y=-x$ starts at $(0,h)$ with $h>0$, stays in $x>0$ for $0<t<T$, and first hits the negative vertical half-axis at $(0,p)$ at time $T>0$, where $p<0$. Reflecting this excursion through the origin gives a solution from $(0,-h)$ that stays in $x<0$ for $0<t<T$ and first hits the positive vertical half-axis at $(0,-p)$ at time $T$.

Oddness makes the vector field change sign under $(x,y)\mapsto(-x,-y)$, so the reflected curve satisfies the same equations with time running forward. The reflection exchanges the two open half-planes and the two vertical half-axes, preserving the elapsed time and the first-hit property.

## Depends on

- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md): for the system and the oddness hypothesis.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=229), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, p. 217, symmetry of (7.26) under central reflection; p. 219, proof of Theorem 7.8, the reflected first hit.
