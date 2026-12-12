# Bollobás–Erdős extremal Randić connectivity index theorem

Among graphs on $n\ge2$ vertices without isolated vertices, the Randić connectivity index $\sum_{uv}(d_ud_v)^{-1/2}$ is at least $\sqrt{n-1}$, with equality exactly for the star $K_{1,n-1}$.

Let $G=(V,E)$ be a finite simple graph with $n=|V|\ge2$ vertices and no isolated vertices, so every degree satisfies $1\le d_v\le n-1$. Its Randić (connectivity) index is

$$R(G)=\sum_{uv\in E}\frac{1}{\sqrt{d_u d_v}}.$$

Then $R(G)\ge\sqrt{n-1}$, with equality if and only if $G\cong K_{1,n-1}$. (For $n=2$ the only such graph is $K_2=K_{1,1}$, with $R=1$.) The hypothesis on isolated vertices cannot be dropped: the edgeless graph has $R=0$.

## Context

Graduate chemical graph theory. Randić's branching index is one of the most used molecular descriptors; Bollobás and Erdős settled its minimum over graphs of given order, and Bollobás, Erdős and Sarkar extended the study to general exponents $\alpha$ in $\sum(d_ud_v)^\alpha$ and to graphs with a given number of edges. The maximum $n/2$ is attained by graphs all of whose components are regular.

## Depends on

None.

## Proof depends on

None.

## Expansion

For each vertex, $\sum_{u\sim v}1/d_v=1$, so $\sum_{uv\in E}(1/d_u+1/d_v)=n$. For integers $1\le a,b\le n-1$, $\sqrt{ab}/(a+b)=1/(\sqrt{a/b}+\sqrt{b/a})\ge\sqrt{n-1}/n$, because with $t=\sqrt{a/b}\in[1/\sqrt{n-1},\sqrt{n-1}]$ the function $t+1/t$ is maximized at the endpoints; equality iff $\{a,b\}=\{1,n-1\}$. Hence $1/\sqrt{ab}=\frac{\sqrt{ab}}{a+b}(1/a+1/b)\ge\frac{\sqrt{n-1}}{n}(1/a+1/b)$, and summing over edges gives $R(G)\ge\sqrt{n-1}$. Equality forces every edge to join a leaf to a vertex of degree $n-1$; such a vertex is adjacent to all others, which are then leaves, so $G\cong K_{1,n-1}$. Lean ingredients: degree sums over neighbourhoods, the elementary inequality on $\sqrt{ab}/(a+b)$, and the star characterization.

## Sources

- Béla Bollobás and Paul Erdős, *Graphs of extremal weights*, Ars Combinatoria 50 (1998) 225–233.
- Béla Bollobás, Paul Erdős and Amites Sarkar, *Extremal graphs for weights*, Discrete Mathematics 200(1–3) (1999) 5–19. <https://doi.org/10.1016/s0012-365x(98)00320-3>
