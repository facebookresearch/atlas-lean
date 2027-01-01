# The Picard operator preserves the closed state ball

Fix an initial time $a\in\mathbb R$, an initial value $z$ in [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md), and $r,T>0$. Let $B=\{y\in\mathbb R^n:\|y-z\|\le r\}$ and $Q=[a,a+T]\times B$. Suppose $f:Q\to\mathbb R^n$ is [continuous](../../../../../Topology/topological-spaces/continuous-map.md), and put $M=\max_{(s,y)\in Q}\|f(s,y)\|$. Set $b=\min\{T,r/M\}$ if $M>0$ and $b=T$ if $M=0$. Write $I=[a,a+b]$ and let $C$ be the set of continuous curves $u:I\to B$.

The Picard operator maps $C$ into itself: for each $u\in C$, the curve given by

$$
(Ku)(t)=z+\int_a^t f(s,u(s))\,ds,\qquad t\in I,
$$

is continuous and takes values in $B$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.2, (2.13), p. 36, and (2.14)–(2.16) with the zero-bound convention and self-map conclusion, p. 37.
