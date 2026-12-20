# First minimum of the imaginary part on Siegel's fundamental domain

Let $g \ge 1$ and let $\Omega$ be a point of
[Siegel's fundamental domain](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/fundamental-domain.md)
$\mathfrak{F}_g$: a symmetric complex $g \times g$ matrix with positive definite imaginary part,
reduced in the sense of Siegel (conditions S. 1–S. 3 of Igusa, *Theta functions*, Chapter V, §4).
Let $Y = \operatorname{Im} \Omega$ and $\lambda_1(Y) = \min_{m \in \mathbb{Z}^g \setminus \{0\}}
\sqrt{{}^t m Y m}$ the first minimum of $\mathbb{Z}^g$ for the norm of $Y$; its square
$\lambda_1(Y)^2 = \min_{m \in \mathbb{Z}^g \setminus \{0\}} {}^t m Y m$ is the first of the
[greedy successive minima](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/succ-min.md)
of $Y$.
Then

$$\lambda_1(Y)^2 \ge \frac{\sqrt 3}{2},$$

that is, ${}^t n Y n \ge \sqrt 3 / 2$ for every $n \in \mathbb{Z}^g \setminus \{0\}$.

Autissier states this for a reduced period matrix, with a reference to Igusa. A proof:
[condition S. 3](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/siegel-s3.md)
says that $Y$ is
[reduced in the sense of Minkowski](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/is-minkowski-reduced.md),
so ${}^t \xi Y \xi \ge Y_{1,1}$ for every $\xi \in \mathbb{Z}^g$ with coprime coordinates, and
hence ${}^t n Y n = d^2\, {}^t \xi Y \xi \ge Y_{1,1}$ for $n = d \xi \ne 0$; conditions S. 1 and
S. 2 give $Y_{1,1} \ge \sqrt 3 / 2$ (the
[lower bound for the first diagonal entry](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/sqrt-three-div-two-le-im-zero-zero.md)).

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.2, p. 5 (the bound $\lambda_1(Y)^2 \ge \sqrt 3 / 2$ for
  a period matrix reduced in the sense of Siegel, with a reference to J. Igusa, *Theta
  functions*, Grundlehren der math. Wissenschaften 194 (1972), §V.4). The published version,
  Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
