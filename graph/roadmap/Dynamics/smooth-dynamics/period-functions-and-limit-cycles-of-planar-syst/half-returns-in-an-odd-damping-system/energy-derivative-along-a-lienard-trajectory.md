# Energy derivative along a Liénard trajectory

**Lemma (Teschl, §7.2, p. 216, (7.26)–(7.27)).** Let $f:\mathbb R\to\mathbb R$ be differentiable with $f(0)=0$, and let $(x(t),y(t))$ solve $\dot x=y-f(x)$ and $\dot y=-x$. For $W(x,y)=(x^2+y^2)/2$, the derivative along the trajectory is

$$\frac{d}{dt}W(x(t),y(t))=-x(t)f(x(t)).$$

In the chain rule $x\dot x+y\dot y$, the terms $xy$ and $-xy$ cancel. The identity uses neither oddness nor the inner and outer sign conditions.

## Depends on

- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md): for the Liénard system in (7.26), not for the sign hypotheses.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=229), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, p. 216, (7.26)–(7.27).
