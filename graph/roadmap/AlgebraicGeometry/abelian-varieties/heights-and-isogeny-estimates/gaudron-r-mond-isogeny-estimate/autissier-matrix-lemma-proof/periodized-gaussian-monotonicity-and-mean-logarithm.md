# Monotonicity and mean logarithm of the periodized Gaussian

Let $g$ be a nonnegative integer, $Y$ a real symmetric positive definite $g \times g$ matrix,
$\psi_Y$ the distance to $\mathbb{Z}^g$ for the norm $\lVert \cdot \rVert_Y$
([Distance to the integer lattice for a positive definite matrix](distance-to-the-integer-lattice.md)),
and $f_Y$ the [periodized Gaussian](../../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md). Let $\nu$ be the Lebesgue measure on
$\mathbb{R}^g$ and $F = [0, 1]^g$.

1. For every $x \in \mathbb{R}^g$ the function $\mathbb{R}_+^* \to \mathbb{R}$, $t \mapsto f_Y(t;
   x) \exp\bigl(\pi t \psi_Y(x)^2\bigr)$, is nonincreasing.
2. For every $t > 0$, $\int_F \log f_Y(t; x) \, d\nu(x) \le -\frac{g}{2} \log t$.

This is Autissier's Lemme 2.3 ($\alpha$ and $\beta$), which he states for $g \ge 1$ (see
Remarks). For the first part, $f_Y(t; x) \exp(\pi t
\psi_Y(x)^2) = \sqrt{\det Y} \sum_m \exp\bigl(-\pi t (\lVert x - m \rVert_Y^2 - \psi_Y(x)^2)\bigr)$
is a sum of nonincreasing exponentials, since $\lVert x - m \rVert_Y \ge \psi_Y(x)$. For the
second, Jensen's inequality for the concave logarithm and the probability measure $\nu$ on $F$,
then the unfolding of the sum over $\mathbb{Z}^g$ into an integral over $\mathbb{R}^g$, give

$$\int_F \log f_Y(t; x) \, d\nu(x) \le \log \int_F f_Y(t; x) \, d\nu(x) = \log \Bigl[\sqrt{\det
Y} \int_{\mathbb{R}^g} \exp\bigl(-\pi t \lVert x \rVert_Y^2\bigr) \, d\nu(x)\Bigr] = -\frac{g}{2}
\log t.$$

## Remarks

Autissier states the lemma in positive dimension. His §2 begins (arXiv:1104.5644v1, §2, p. 2):
"Soit $g$ un entier $\ge 1$. On note $\mathbb{S}_g$ l’ensemble des matrices
$Y \in \mathrm{M}_g(\mathbb{R})$ symétriques définies positives." Before the lemma he fixes
(p. 3): "Dans la suite de cette section, on fixe un $Y \in \mathbb{S}_g$ et on note simplement
$\lVert \; \rVert$ et $\psi$ au lieu de $\lVert \; \rVert_Y$ et $\psi_Y$. Désignons par $\nu$ la
mesure de Lebesgue sur $\mathbb{R}^g$, et posons $F = [0; 1]^g$." and (p. 3): "Pour tout
$(t; x) \in \mathbb{R}_+^* \times \mathbb{R}^g$, on pose
$f_Y(t; x) = \sqrt{\det(Y)} \sum_{m \in \mathbb{Z}^g} \exp(-\pi t \lVert x - m \rVert^2)$."
His Lemme 2.3 (p. 3) reads: "Lemme 2.3 : On a les propriétés suivantes. ($\alpha$) Soit
$x \in \mathbb{R}^g$. L’application $\mathbb{R}_+^* \to \mathbb{R}$ qui à $t$ associe
$f_Y(t; x) \exp(\pi t \psi(x)^2)$ est décroissante. ($\beta$) Soit $t \in \mathbb{R}_+^*$. On a
l’estimation $\int_F \ln f_Y(t; x) \mathrm{d}\nu(x) \le -\frac{g}{2} \ln t$." (the definition of
$f_Y$ is displayed in the source).

The statement above also covers $g = 0$: then $\mathbb{R}^0$ is a point, of measure $1$, so
$\psi_Y = 0$ and $f_Y(t; x) = 1$; the function in 1 is constant, and 2 reads $0 \le 0$.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: the standing assumption $g \ge 1$ of §2, p. 2; Lemme 2.3
  and its proof, pp. 3–4. The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
