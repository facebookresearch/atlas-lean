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

- Prove that $\det A=\sum_{j=1}^{3}(-1)^{3+j}a_{3j}\det A_{3j}$ for every real $3\times3$ matrix $A=(a_{ij})$, where $A_{3j}$ is $A$ with row $3$ and column $j$ deleted (used without proof in Teschl, 2012, §3.3, p. 74, before (3.52)).
- Prove that $(W(u,v))'(t)=u(t)v''(t)-u''(t)v(t)$ for all $u,v\in C^2(I;\mathbb R)$ and $t\in I$ (used without proof in Teschl, 2012, §3.5, p. 88, (3.112)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, p. 88, (3.112); §3.3, p. 74, before (3.52).
- Author's preliminary version of Teschl (2012), `ode.pdf`, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e, read; the step locators follow its printed pages.
