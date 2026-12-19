# Scalar solutions with prescribed initial data

Let $n\ge1$, let $I\subseteq\mathbb R$ be an open interval, let $s\in I$, and let $q_0,\ldots,q_{n-1}:I\to\mathbb R$ be [continuous](../../../../Topology/topological-spaces/continuous-map.md). For every $a=(a_0,\ldots,a_{n-1})\in\mathbb R^n$, including $a=0$, there is a unique real [$C^n$](../continuous-differentiability-on-a-set.md) function $u:I\to\mathbb R$ satisfying

$$
u^{(n)}(t)+\sum_{j=0}^{n-1}q_j(t)u^{(j)}(t)=0
\quad(t\in I),\qquad
u^{(j)}(s)=a_j\quad(0\le j<n).
$$

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)

## Proof depends on

- [Scalar solutions give companion-system solutions](scalar-solutions-and-companion-system-solutions.md)
- [The companion system of a scalar linear equation](companion-system-of-a-scalar-linear-equation.md)

## Expansion

- Prove that for every continuous $B:I\to\mathbb R^{n\times n}$, every $s\in I$ and every $a\in\mathbb R^n$, the system $X'(t)=B(t)X(t)$ has exactly one continuously differentiable solution $X:I\to\mathbb R^n$ with $X(s)=a$ (Teschl, 2012, §3.4, p. 81, Theorem 3.9).
- Find a source for the backward direction: that the first coordinate $X_0$ of every solution $X$ of the [companion system](companion-system-of-a-scalar-linear-equation.md) on $I$ is a $C^n$ solution of the equation, with $X_0^{(j)}=X_j$ for $0\le j<n$; Teschl (2012) states it only for constant coefficients (§3.3, p. 75, proof of Theorem 3.7).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=98), AMS Graduate Studies in Mathematics 140, §3.5, p. 87, (3.103); §3.4, p. 81, Theorem 3.9; §3.3, p. 75, proof of Theorem 3.7, for the constant-coefficient case of the backward direction.
- Author's preliminary version of Teschl (2012), `ode.pdf`, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e, read; the step locators follow its printed pages.
