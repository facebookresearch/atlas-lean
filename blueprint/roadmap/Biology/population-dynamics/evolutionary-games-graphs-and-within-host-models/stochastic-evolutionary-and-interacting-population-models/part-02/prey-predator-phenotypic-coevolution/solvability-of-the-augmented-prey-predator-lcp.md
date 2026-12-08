# Solvability of the augmented prey-predator LCP

This page concerns a linear complementarity problem whose matrix has the block shape of the prey–predator interaction matrix, with a zero lower-right block. It asks whether such a problem always has a solution.

**Linear complementarity problem.** Given a matrix $\widetilde M\in\mathbb R^{u\times u}$ and a vector $\widetilde q\in\mathbb R^u$, the linear complementarity problem with matrix $\widetilde M$ and vector $\widetilde q$ seeks a vector $z\in\mathbb R^u$ such that, for every $1\le j\le u$, $z_j\ge0$ and $(\widetilde Mz+\widetilde q)_j\ge0$, and such that $(\widetilde Mz+\widetilde q)^{T}z=0$, where $^{T}$ denotes transposition. A vector $z$ with these properties is a solution of the problem.

**Block data.** $d$ and $m$ are positive integers (the numbers of prey and predator types). $M\in\mathbb R^{d\times d}$ is a real matrix, $q\in\mathbb R^d$ a real vector, $D\in\mathbb R^m_+$ a vector with non-negative entries, and $B\in\mathbb R_+^{d\times m}$ a matrix with non-negative entries, whose transpose is $B^{T}$. The augmented problem has $u = d+m$, the block matrix $\begin{pmatrix}M & B\\ -B^{T} & 0\end{pmatrix}$, whose lower-right block $0$ is the $m\times m$ zero matrix, and the vector $(q, D)\in\mathbb R^{d+m}$ obtained by stacking $q$ over $D$.

**Theorem.** For every $M\in\mathbb R^{d\times d}$, $q\in\mathbb R^d$, $D\in\mathbb R^m_+$ and $B\in\mathbb R_+^{d\times m}$ such that every row of $B$ has a positive entry (every prey type is eaten by some predator), the linear complementarity problem with matrix $\begin{pmatrix}M & B\\ -B^{T} & 0\end{pmatrix}$ and vector $(q, D)$ has a solution.

## Sources

- Manon Costa, Céline Hauzy, Nicolas Loeuille, Sylvie Méléard, "Stochastic eco-evolutionary model of a prey-predator community", arXiv (2014). Section 3, Theorem 3.3. <https://doi.org/10.48550/arXiv.1407.3069>. Published version: Journal of Mathematical Biology 72(3) (2016), 573–622, <https://doi.org/10.1007/s00285-015-0895-y>; the locator above refers to the arXiv version.
