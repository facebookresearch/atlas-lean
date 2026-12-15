# Rauzy graphs of one-dimensional subshifts of finite type

Let $\mathcal{A}$ be a finite alphabet, let $H\subseteq\mathcal{A}^{\mathbb{Z}}$ be a one-dimensional [subshift of finite type](subshifts-of-finite-type-on-groups.md), and let $M\geq 1$ be an integer. For an integer $r\geq 1$, let $\mathcal{L}_H(r)$ be the set of words of length $r$ occurring in points of $H$.

The Rauzy graph of order $M$ of $H$ is the directed graph obtained from the vertex set $\mathcal{L}_H(M)$ and the edges

$$
(u_1\cdots u_M,u_2\cdots u_{M+1})\quad\text{for }u_1\cdots u_{M+1}\in\mathcal{L}_H(M+1),
$$

by iteratively removing vertices having in-degree $1$ or out-degree $1$, together with their incident edges. In-degree and out-degree count, respectively, incoming and outgoing edges in the graph at that stage. The edge displayed above has label $u_{M+1}$. The alphabet and $H$ may be empty; the graph may have no vertices.

## Depends on

- [Subshifts of finite type on a finitely generated group](subshifts-of-finite-type-on-groups.md)

## Proof depends on

None.

## Sources

S. J. Esnay and M. Sablik, Parametrization by horizontal constraints in the study of algorithmic properties of $\mathbb{Z}^2$-subshifts of finite type, Discrete and Continuous Dynamical Systems 43, no. 5, 2002–2046, 2023, https://doi.org/10.3934/dcds.2023001; read in arXiv:2203.00434v2: Section 1.2.
