# The companion system of a scalar linear equation

Let $n\ge1$, let $I\subseteq\mathbb R$ be an open interval, possibly empty, and let $q_0,\ldots,q_{n-1}:I\to\mathbb R$ be [continuous](../../../../Topology/topological-spaces/continuous-map.md). The companion system of the scalar equation

$$
u^{(n)}(t)+\sum_{j=0}^{n-1}q_j(t)u^{(j)}(t)=0
$$

is $X'(t)=A(t)X(t)$, where $A:I\to\mathbb R^{n\times n}$ is defined, for $0\le i,j<n$, by

$$
A_{ij}(t)=
\begin{cases}
1,&0\le i<n-1\text{ and }j=i+1,\\
-q_j(t),&i=n-1,\\
0,&\text{otherwise}.
\end{cases}
$$

Here a solution of the system is a [continuously differentiable](../continuous-differentiability-on-a-set.md) function $X:I\to\mathbb R^n$ satisfying the equation at every $t\in I$. For $n=1$, the matrix is $A(t)=(-q_0(t))$.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=98), AMS Graduate Studies in Mathematics 140, §3.5, p. 87, (3.102)–(3.104); §3.3, p. 74, (3.49)–(3.51).
- Author's preliminary version of Teschl (2012), `ode.pdf`, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e, read; the step locators follow its printed pages.
