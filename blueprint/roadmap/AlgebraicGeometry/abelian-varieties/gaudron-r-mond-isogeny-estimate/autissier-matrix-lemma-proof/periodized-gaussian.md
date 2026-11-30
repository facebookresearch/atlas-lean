# The periodized Gaussian of a positive definite matrix

Let $g \ge 1$ and $Y$ a real symmetric positive definite $g \times g$ matrix, with the norm
$\lVert x \rVert_Y = \sqrt{{}^t x Y x}$ on $\mathbb{R}^g$. For $(t, x) \in \mathbb{R}_+^* \times
\mathbb{R}^g$ put

$$f_Y(t; x) = \sqrt{\det(Y)} \sum_{m \in \mathbb{Z}^g} \exp\bigl(-\pi t \lVert x - m
\rVert_Y^2\bigr).$$

The series converges, and $f_Y(t; \cdot)$ is a positive $\mathbb{Z}^g$-periodic function. The
series $\sum_{n \in \mathbb{Z}^g} \exp\bigl(-\pi\, {}^t(n + b) Y (n + b)\bigr) = f_Y(1; -b) /
\sqrt{\det Y}$ appears, written out, as the right side of the Lean library's
`Javanpeykar.exp_mul_norm_riemannTheta_le`.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: the definition of $f_Y$, p. 3. The published version,
  Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
