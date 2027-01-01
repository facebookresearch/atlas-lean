# Finite Picard-iterate bound from an Euler polygon's defect

Fix $a\in\mathbb R$, $z\in\mathbb R^n$, and $r,T>0$. Take $B=\{y\in\mathbb R^n:\|y-z\|\le r\}$ and $Q=[a,a+T]\times B$. Let $f:Q\to\mathbb R^n$ be continuous and satisfy $\|f(s,y)-f(s,w)\|\le L\|y-w\|$ for $s\in[a,a+T]$, $y,w\in B$, and some $L\ge0$. Put $M=\max_{(s,y)\in Q}\|f(s,y)\|$ and $b=\min\{T,r/M\}$ when $M>0$, with $b=T$ when $M=0$.

On $I=[a,a+b]$, let $P_h$ be the [Euler polygon](euler-polygon.md) for $x'=f(t,x)$ with $x(a)=z$ and step size $h>0$. Let $K$ be the [Picard operator](picard-operator-preserves-closed-state-ball.md) on continuous curves $I\to B$, so $(Ku)(t)=z+\int_a^t f(s,u(s))\,ds$. Write $\|v\|_\infty=\sup_{t\in I}\|v(t)\|$ for the [supremum norm](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md). For every integer $m\ge1$, the $m$-fold iterate of $K$ satisfies

$$
\|P_h-K^m(P_h)\|_\infty\le \|P_h-K(P_h)\|_\infty\sum_{j=0}^{m-1}\frac{(Lb)^j}{j!},
$$

where the summand at $j=0$ is $1$, also when $L=0$.

## Depends on

- [Euler polygon of an initial value problem](euler-polygon.md)
- [The Picard operator preserves the closed state ball](picard-operator-preserves-closed-state-ball.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)

## Proof depends on

- [Confinement and slope bound for Euler polygons](confinement-and-slope-bound-for-euler-polygons.md)
- [Factorial comparison of Picard iterates](factorial-comparison-of-picard-iterates.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, (2.71)–(2.72), p. 55, and (2.77), p. 57; §2.2, (2.16) and the convention following it, p. 37.
