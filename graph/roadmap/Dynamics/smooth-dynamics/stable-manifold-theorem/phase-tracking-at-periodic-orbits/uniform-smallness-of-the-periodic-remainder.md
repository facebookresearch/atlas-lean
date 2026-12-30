# Uniform smallness of the nonlinear remainder along a periodic orbit

**Lemma (Teschl, §12.3, (12.13)–(12.14) and proof of Theorem 12.8, pp. 319–320).** Let $f$ be a $C^1$ vector field on an open set $U\subseteq\mathbb R^n$, and let $q:\mathbb R\to U$ be a solution of $\dot q=f(q)$ with period $T>0$. For any solution $x$ near $q$ at the same time, put $y(t)=x(t)-q(t)$. The equation for $y$ is $\dot y=A(t)y+R(t,y)$, where $A(t)=Df(q(t))$ and

$$
R(t,y)=f(q(t)+y)-f(q(t))-A(t)y.
$$

The remainder is $T$-periodic in $t$ and satisfies $R(t,0)=0$ and $D_yR(t,0)=0$. For every $\varepsilon>0$ there is a radius $r>0$ such that $q(t)+y\in U$ and $\|D_yR(t,y)\|<\varepsilon$ for all real $t$ and all $\|y\|<r$, where the derivative is measured in the operator norm induced by the Euclidean norm.

Subtracting the equations for $x$ and $q$ gives the translated equation. The derivative of the remainder is $Df(q(t)+y)-Df(q(t))$, which is continuous and vanishes at $y=0$. By periodicity it suffices to choose the radius for $t\in[0,T]$; compactness gives one radius that works throughout that interval.

## Depends on

- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=330), AMS GSM 140, §12.3, equations (12.13)–(12.14), p. 319, for the translated equation and the vanishing remainder and derivative; proof of Theorem 12.8, p. 320, for reducing the estimates to one compact period.
