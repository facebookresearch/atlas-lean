# Sup and $L^2$ arithmetic Euler characteristics agree to lower order

Let $X$ be an arithmetic variety of dimension $n$ (an integral scheme, projective and flat over
$\mathbb{Z}$), and fix a measure $d\mu$ on $X(\mathbb{C})$ that is the push-forward of a pointwise
positive measure on a resolution of singularities of $X(\mathbb{C})$; it defines the $L^2$ norm
$\lVert s \rVert_{L^2} = (\int |s(z)|^2 \, d\mu)^{1/2}$ on $\Gamma(X, \mathcal{L})_\mathbb{C}$ for
each hermitian line bundle $\bar{\mathcal{L}}$, beside the sup norm. For hermitian line bundles
$\bar{\mathcal{E}}$, $\bar{\mathcal{L}}$ and $\bar{\mathcal{M}}$ on $X$, written additively,

$$\chi_{\sup}(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}}) =
\chi_{L^2}(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}}) + O\bigl(N^{n-1} \log(N +
j)\bigr),$$

$$h^0_{\sup}(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}}) =
h^0_{L^2}(\bar{\mathcal{E}} + N\bar{\mathcal{L}} - j\bar{\mathcal{M}}) + O\bigl(N^{n-1} \log(N +
j)\bigr).$$

Here $\chi$ and $h^0$ are the arithmetic Euler characteristic and the logarithm of the number of
lattice points of norm at most $1$ of $\Gamma(X, \cdot)$ for the norm named.

## Proof

Gromov's inequality, in the form of Yuan's Proposition 2.13 for the three bundles $\bar{\mathcal{E}}$,
$\bar{\mathcal{L}}$, $-\bar{\mathcal{M}}$, gives a constant $c > 0$ with $c(N + j)^{-n} \lVert \cdot
\rVert_{\sup} \le \lVert \cdot \rVert_{L^2} \le \lVert \cdot \rVert_{\sup}$ on these spaces of
sections, the second inequality because $d\mu$ is a probability measure. Yuan's Proposition 2.6
(2), (3), on two norms on one lattice whose ratio is bounded on both sides, turns this comparison
into the two estimates.

## Remarks

Part (1) of Yuan's Corollary 2.7, the common expansion of the four invariants of $N\bar{\mathcal{L}}$
for ample $\bar{\mathcal{L}}$, is the [arithmetic Hilbert–Samuel theorem](../../arithmetic-hilbert-samuel-theorem.md)
together with Zhang's bases of small sections.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../arithmetic-variety.md), for
  $\chi_{\sup}$ and the lattices of sections

## Proof depends on

- [Gromov's inequality](../../gromov-inequality.md), of which Yuan's Proposition 2.13 is a special
  case

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", Invent. Math. 173 (2008), 603–649,
  arXiv:math/0612424 (version 2), <https://arxiv.org/abs/math/0612424v2>: §2.3.2 and Corollary 2.7
  (2) with its proof, p. 16; Proposition 2.13, pp. 23–25. The arXiv version was read; it was not
  compared with the published text.
