# Mean square distance to the integer lattice

Let $g \ge 1$ and $Y$ a real symmetric positive definite $g \times g$ matrix, with the
[distance](distance-to-the-integer-lattice.md) $\psi_Y$ to $\mathbb{Z}^g$ and the
[inhomogeneous minimum](inhomogeneous-minimum.md) $\mu(Y)$.
Let $\nu$ be the Lebesgue measure on $\mathbb{R}^g$ and $F = [0, 1]^g$. Then

$$\int_F \psi_Y(x)^2 \, d\nu(x) \ge \frac{\mu(Y)^2}{3}.$$

This is Autissier's Lemme 2.2. In the proof, take $y \in \mathbb{R}^g$ with $\psi_Y(y) = \mu(Y)$.
For $x \in \mathbb{R}^g$ and $m, n \in \mathbb{Z}^g$ the parallelogram identity gives

$$2 \lVert x - m \rVert_Y^2 + 2 \lVert x - y - n \rVert_Y^2 = \lVert y - m + n \rVert_Y^2 + \lVert 2x
- y - m - n \rVert_Y^2 \ge \psi_Y(y)^2 + \psi_Y(2x - y)^2,$$

so $2 \psi_Y(x)^2 + 2 \psi_Y(x - y)^2 \ge \mu(Y)^2 + \psi_Y(2x - y)^2$. Integrate over $F$: by the
$\mathbb{Z}^g$-periodicity of $\psi_Y$ the integrals of $\psi_Y(x - y)^2$ and of $\psi_Y(x)^2$
agree, and that of $\psi_Y(2x - y)^2$ is also the same, as $x \mapsto 2x - y$ maps $F$ onto a
fundamental domain counted $2^g$ times with the measure multiplied by $2^g$. Hence $4 \int_F
\psi_Y^2 \ge \mu(Y)^2 + \int_F \psi_Y^2$.

## Depends on

- [Distance to the integer lattice for a positive definite matrix](distance-to-the-integer-lattice.md)
- [Inhomogeneous minimum of a positive definite matrix](inhomogeneous-minimum.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: Lemme 2.2 and its proof, p. 3. The published version,
  Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
