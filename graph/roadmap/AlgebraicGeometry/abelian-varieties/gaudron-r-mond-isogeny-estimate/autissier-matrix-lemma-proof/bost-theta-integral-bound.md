# Bost's bound by integrals of theta functions

Let $k$ be a number field and $A$ an
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over $k$ with a principal [polarization](../../polarization.md) $L$. For each embedding
$\sigma \colon k \hookrightarrow \mathbb{C}$, let $\tau_\sigma$ be the point of Siegel's
fundamental domain with $(A_\sigma, L_\sigma)$ isomorphic, as a principally polarized complex
abelian variety, to $\mathbb{C}^g / (\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$
([reduced period matrix](reduced-period-matrix-of-a-principal-polarization.md)), let $y_\sigma =
\operatorname{Im} \tau_\sigma$, and define $F_\sigma \colon \mathbb{C}^g \to \mathbb{C}$ by

$$F_\sigma(\tau_\sigma p + q) = \det(2 y_\sigma)^{1/4} \sum_{n \in \mathbb{Z}^g} \exp\bigl(i \pi\,
{}^t(n + p)\, \tau_\sigma (n + p) + 2 i \pi\, {}^t n q\bigr) \qquad (p, q \in \mathbb{R}^g).$$

Let $h(A) = h_F(A) + \frac{g}{2} \log \pi$, with $h_F$ the
[stable Faltings height](../../stable-faltings-height/faltings-height.md), and $a = -\bigl(h(A) +
\frac{g}{2} \log (2\pi)\bigr) / 2$. Then

$$a \le \frac{1}{[k : \mathbb{Q}]} \sum_{\sigma \colon k \hookrightarrow \mathbb{C}}
\int_{(\mathbb{R}^g / \mathbb{Z}^g)^2} \log \lvert F_\sigma(\tau_\sigma p + q) \rvert \, dp \, dq.$$

This is Théorème 8.1 of Gaudron and Rémond, *Théorème des périodes et degrés minimaux
d'isogénies*, the theorem of Bost that Autissier uses as his Théorème 3.1; Gaudron and Rémond write
that it is stated in Bost's notes and taken up by Graftieaux, with no published proof, and prove
it in their appendix.

## Expansion

This node is still to be broken down. A good expansion states and links, following the appendix
of Gaudron and Rémond (§8, pp. 34–37):

- Lemme 8.2: the $L^2$ normalization $\int \lvert F_\sigma \rvert^2 = 1$, and the function
  $\vartheta_\sigma = F_\sigma \exp\bigl(\frac{\pi}{2}\, {}^t z\, y_\sigma^{-1} z - i \pi\, {}^t p
  \tau_\sigma p\bigr)$, a theta function for the Appell–Humbert data $H_\sigma(z, z') = {}^t \bar
  z\, y_\sigma^{-1} z'$, $\chi_\sigma(\tau_\sigma m + n) = (-1)^{{}^t m n}$, with $\lvert
  \vartheta_\sigma(z) \rvert = \lvert F_\sigma(z) \rvert \exp\bigl(\frac{\pi}{2} H_\sigma(z,
  z)\bigr)$; the Lean library proves this lemma as
  `Siegel.normalizedTheta_properties_of_mem_fundamentalDomain`, which has no page yet;
- Lemme 8.3: for a point $x \in A(K)$ off the divisor of a symmetric representative of $L$,
  $a \le \hat h_L(x) + \frac{1}{[K : \mathbb{Q}]} \sum_\sigma \log \lvert F_\sigma(z_\sigma)
  \rvert$, with $\hat h_L$ the Néron–Tate height and $z_\sigma$ a logarithm of $x$, proved with a
  Moret-Bailly model of $(A, L, x)$ and the slopes of the adelic hermitian bundles involved;
- the proof of Théorème 8.1: comparing the integral with its Riemann sums on the grid $(N^{-1}
  \mathbb{Z}^g / \mathbb{Z}^g)^2$, through which the logarithms of the $N$-torsion points run
  exactly, averaging Lemme 8.3 over these points, using Raynaud's theorem (the former
  Manin–Mumford conjecture) to bound by $O(N^{2g - 2})$ the torsion points on the divisor, and
  letting the truncation $\max(-X, \log \lvert F_\sigma \rvert)$ go to $\log \lvert F_\sigma
  \rvert$ by monotone convergence.

## Depends on

- [Stable Faltings height](../../stable-faltings-height/faltings-height.md)
- [Polarization](../../polarization.md), for principal polarizations
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [A reduced period matrix of a principally polarized complex abelian variety](reduced-period-matrix-of-a-principal-polarization.md),
  for the period matrices $\tau_\sigma$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322> (the published version was not
  read); read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  §8, Théorème 8.1, p. 34, Lemmes 8.2 and 8.3 with their proofs, pp. 34–36, and the proof of
  Théorème 8.1, pp. 36–37.
- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: Théorème 3.1 (Bost), p. 5, whose proof refers to the
  appendix of Gaudron and Rémond.
