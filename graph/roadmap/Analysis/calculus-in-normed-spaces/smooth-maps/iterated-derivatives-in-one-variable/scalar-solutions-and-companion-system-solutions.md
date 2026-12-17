# Scalar solutions and companion-system solutions

Let $n\ge1$, let $I\subseteq\mathbb R$ be an open interval, possibly empty, and let $q_0,\ldots,q_{n-1}:I\to\mathbb R$ be [continuous](../../../../Topology/topological-spaces/continuous-map.md). Let $\mathcal S$ be the set of real [$C^n$](../continuous-differentiability-on-a-set.md) solutions on $I$ of

$$
u^{(n)}+\sum_{j=0}^{n-1}q_j u^{(j)}=0,
$$

and let $\mathcal V$ be the set of solutions on $I$ of its [companion system](companion-system-of-a-scalar-linear-equation.md). Write the coordinates of $X\in\mathcal V$ as $X=(X_0,\ldots,X_{n-1})^{\mathsf T}$. The map

$$
\mathcal S\longrightarrow\mathcal V,\qquad
u\longmapsto\bigl(u,u',\ldots,u^{(n-1)}\bigr)^{\mathsf T}
$$

is a bijection with inverse $X\mapsto X_0$. This includes $I=\varnothing$.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [The companion system of a scalar linear equation](companion-system-of-a-scalar-linear-equation.md)

## Proof depends on

None.

## Expansion

- Prove that for every $u\in\mathcal S$ the vector $\bigl(u,u',\ldots,u^{(n-1)}\bigr)^{\mathsf T}$ is continuously differentiable and solves the companion system (stated without proof in Teschl, 2012, §3.5, p. 87).
- Prove that every $X\in\mathcal V$ satisfies $X_0\in C^n(I;\mathbb R)$, $X_0^{(i)}=X_i$ for $0\le i<n$, and $X_0\in\mathcal S$ (stated without proof in Teschl, 2012, §3.3, p. 75, proof of Theorem 3.7).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=98), AMS Graduate Studies in Mathematics 140, §3.5, p. 87, (3.102)–(3.104); §3.3, pp. 74–75, (3.49)–(3.51) and the proof of Theorem 3.7.
