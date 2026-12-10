# Confinement and slope bound for Euler polygons

Fix $(a,z)$ in an open set $U\subseteq\mathbb R\times\mathbb R^n$. For $r,T>0$, put $B=\{y\in\mathbb R^n:\|y-z\|\le r\}$ and suppose $Q=[a,a+T]\times B\subseteq U$. Let $f:U\to\mathbb R^n$ be continuous on $Q$. Write $M=\max_{(s,y)\in Q}\|f(s,y)\|$ and $b=\min\{T,r/M\}$, with $b=T$ if $M=0$.

For every $h>0$, the Euler polygon $P_h$ with initial data $(a,z)$ stays in $B$ throughout $I=[a,a+b]$. Its increments on this interval satisfy

$$
\|P_h(t)-P_h(s)\|\le M|t-s|\qquad (s,t\in I).
$$

## Depends on

- [Euler polygon of an initial value problem](euler-polygon.md)
- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md) — the closed Euclidean ball.

## Proof depends on

- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, (2.71)–(2.72) and the adjoining text, p. 55; §2.2, (2.16) and the convention following it, p. 37.
