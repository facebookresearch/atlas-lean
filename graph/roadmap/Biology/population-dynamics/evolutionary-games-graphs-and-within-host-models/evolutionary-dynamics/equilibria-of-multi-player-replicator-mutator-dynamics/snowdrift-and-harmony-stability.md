# Repulsion and attraction in Snowdrift and Harmony games

Consider a two-player game with payoff matrix $\bigl(\begin{smallmatrix}1&S\\ T&0\end{smallmatrix}\bigr)$
and symmetric mutation probability $0<q<1/2$. The real payoffs $T,S$ satisfy
either the Snowdrift ordering ($1<T\le 2$, $0<S<1$) or the Harmony ordering
($0\le T<1$, $0<S\le 1$).

Write $F$ for the [two-strategy field](../replicator-mutator-field-2.md) with
$d=2$, $(a_0,a_1)=(S,1)$ and $(b_0,b_1)=(0,T)$. A solution here is a function
$x:\mathbb R\to\mathbb R$ with derivative $x'(t)=F(x(t))$ at every $t\ge 0$.

- There is a $\delta>0$ such that every solution starting at $0<x(0)<\delta$
  reaches $x(t)\ge\delta$ at some $t\ge 0$.
- For each $x_*\in(0,1)$ with $F(x_*)=0$, there are $\delta,C,\alpha>0$ such
  that every solution starting at $|x(0)-x_*|<\delta$ satisfies
  $|x(t)-x_*|\le C e^{-\alpha t}|x(0)-x_*|$ for every $t\ge 0$.

## Sources

- Manh Hong Duong and The Anh Han, *On equilibrium properties of the replicator–mutator equation in deterministic and random games*, arXiv:1904.09805v2 (2019), published in [*Dynamic Games and Applications* 10, 641–663](https://doi.org/10.1007/s13235-019-00338-8), Section 2.2 (stability; quantitative statements for global forward solutions proved here) (not read; unverified)
