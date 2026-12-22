# Sup and $L^2$ arithmetic Euler characteristics agree to lower order

Let $X$ be an arithmetic variety of dimension $n$ (an integral scheme, projective and flat over
$\mathbb{Z}$), and fix a probability measure $d\mu$ on $X(\mathbb{C})$ that is the push-forward of a
pointwise positive measure on a resolution of singularities of $X(\mathbb{C})$; it defines the $L^2$
norm $\lVert s \rVert_{L^2} = (\int |s(z)|^2 \, d\mu)^{1/2}$ on $\Gamma(X, \mathcal{L})_\mathbb{C}$
for each hermitian line bundle $\bar{\mathcal{L}}$, beside the sup norm. For hermitian line bundles
$\bar{\mathcal{E}}$, $\bar{\mathcal{L}}$ and $\bar{\mathcal{M}}$ on $X$, written additively, as $N,
j \to \infty$ with either $\mathcal{M}_\mathbb{Q}$ ample or $j = O(N)$,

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
into the two estimates, with errors $r \log(c^{-1}(N + j)^n) + O(r \log r)$ for $r =
\operatorname{rank} \Gamma(\mathcal{E} + N\mathcal{L} - j\mathcal{M})$. In either regime $r =
O(N^{n-1})$: when $\mathcal{M}_\mathbb{Q}$ is ample, multiplication by a nonzero section of
$j\mathcal{M}$, for $j$ large, embeds $\Gamma(\mathcal{E} + N\mathcal{L} - j\mathcal{M})_\mathbb{Q}$
into $\Gamma(\mathcal{E} + N\mathcal{L})_\mathbb{Q}$, and when $j = O(N)$ the rank is $O((N +
j)^{n-1})$.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../../arithmetic-intersection-theory/arithmetic-variety.md), for
  $\chi_{\sup}$ and the lattices of sections

## Proof depends on

- [Gromov's inequality](../../gromov-inequality.md), of which Yuan's Proposition 2.13 is a special
  case
- [Small elements of normed lattices](../../small-elements-of-normed-lattices.md), for Gillet and
  Soulé's estimate $h^0 - h^1 = \chi + O(r \log r)$ (Yuan's Theorem 2.5), on which Yuan's
  Proposition 2.6 (2), (3) rest, stated there in Moriwaki's explicit form (its item 1)

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", Invent. Math. 173 (2008), 603–649,
  arXiv:math/0612424 (version 2), <https://arxiv.org/abs/math/0612424v2>: Theorem 2.5, p. 13, which
  Yuan quotes from Gillet and Soulé; Proposition 2.6 (2), (3), pp. 13–14, with their proofs, p. 14;
  §2.3.2 and Corollary 2.7 (2) with its proof, p. 16; Proposition 2.13, pp. 23–25. The arXiv version
  was read; it was not compared with the published text.
