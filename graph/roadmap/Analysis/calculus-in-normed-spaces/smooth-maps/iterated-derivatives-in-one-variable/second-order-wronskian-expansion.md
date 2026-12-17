# Second-order expansion of an augmented Wronskian

Let $I\subseteq\mathbb R$ be an open interval, possibly empty, and let $u,v,x\in$ [$C^2(I;\mathbb R)$](../continuous-differentiability-on-a-set.md). For every $t\in I$, their [Wronskians](wronskian.md) and [derivatives](../../frechet-derivatives/derivative-at-a-point.md) satisfy

$$
W(u,v,x)(t)=W(u,v)(t)x''(t)-(W(u,v))'(t)x'(t)+W(u',v')(t)x(t).
$$

## Depends on

- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [Wronskian](wronskian.md)
- [Fréchet derivative at a point](../../frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Expansion

- Prove that $\det A=\sum_{j=1}^{3}(-1)^{3+j}a_{3j}\det A_{3j}$ for every real $3\times3$ matrix $A=(a_{ij})$, where $A_{3j}$ is $A$ with row $3$ and column $j$ deleted (used without proof in Teschl, 2012, §3.5, p. 88, (3.112)).
- Prove that $(W(u,v))'(t)=u(t)v''(t)-u''(t)v(t)$ for all $u,v\in C^2(I;\mathbb R)$ and $t\in I$ (used without proof in Teschl, 2012, §3.5, p. 88, (3.112)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, p. 88, (3.112).
