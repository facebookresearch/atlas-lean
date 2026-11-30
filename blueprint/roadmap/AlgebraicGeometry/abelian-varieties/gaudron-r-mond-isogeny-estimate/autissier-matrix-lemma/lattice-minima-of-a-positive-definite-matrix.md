# Minima of the integer lattice for a positive definite matrix

Let $g \ge 1$ be an integer and $\mathbb{S}_g$ the set of real symmetric positive definite $g
\times g$ matrices. For $Y \in \mathbb{S}_g$, give $\mathbb{R}^g$ the euclidean norm
$\lVert x \rVert_Y = \sqrt{{}^t x Y x}$ and put, for $x \in \mathbb{R}^g$,

$$\psi_Y(x) = \min_{m \in \mathbb{Z}^g} \lVert x - m \rVert_Y,$$

the distance from $x$ to the lattice $\mathbb{Z}^g$. The **first minimum** $\lambda_1(Y)$ and the
**inhomogeneous minimum** $\mu(Y)$ of $Y$ are the real numbers

$$\lambda_1(Y) = \min_{m \in \mathbb{Z}^g \setminus \{0\}} \lVert m \rVert_Y \qquad \text{and}
\qquad \mu(Y) = \max_{x \in \mathbb{R}^g} \psi_Y(x).$$

The minima and the maximum are attained: $\mathbb{Z}^g$ is discrete in $\mathbb{R}^g$, and
$\psi_Y$ is continuous and $\mathbb{Z}^g$-periodic. So $\lambda_1(Y)$ is the
[first minimum](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md)
of the lattice $\mathbb{Z}^g$ in the inner product space $(\mathbb{R}^g, \langle x, x' \rangle_Y =
{}^t x Y x')$, and $\mu(Y)$ is its covering radius. The square $\lambda_1(Y)^2$ is also the first successive
minimum of the form ${}^t x Y x$ on $\mathbb{Z}^g$ in the Lean library's minima of positive definite
matrices: `Matrix.PosDef.succMin` at the index $0$, which the last clause of
`Matrix.PosDef.successiveMinima_properties` characterizes as $\min \{{}^t m Y m : m \in
\mathbb{Z}^g \setminus \{0\}\}$.

## Depends on

- [First minimum](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md),
  for $\lambda_1(Y)$

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §2, the notation $\mathbb{S}_g$, p. 2, and Définitions,
  p. 3. The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
