# Autissier's lower bound for the height by the injectivity diameters

Let $K$ be a number field and $(A, L)$ a principally [polarized](../../rigidity-line-bundles-and-duality/polarization.md)
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over $K$. For each embedding $\sigma \colon K \hookrightarrow \mathbb{C}$ let
$\rho(A_\sigma, L_\sigma)$ be the [injectivity diameter](injectivity-diameter-of-a-polarization.md)
of the principally polarized complex abelian variety $(A_\sigma, L_\sigma)$, the first minimum of
its lattice of periods for the norm given by its Riemann form, and put

$$\rho_\sigma = \min\Bigl(\rho(A_\sigma, L_\sigma), \sqrt{\frac{\pi}{3g}}\Bigr), \qquad \kappa =
\sqrt{\frac{3}{2 \pi^3 e}}.$$

Then

$$h_F(A) \ge \frac{1}{[K : \mathbb{Q}]} \sum_{\sigma \colon K \hookrightarrow \mathbb{C}}
\Bigl(\frac{\pi}{6 \rho_\sigma^2} + g \log\bigl(\kappa\, \rho_\sigma \sqrt{g}\bigr)\Bigr),$$

where $h_F(A)$ is the [stable Faltings height](../../stable-faltings-height/faltings-height.md) in
Faltings' normalization (Autissier's $h_{Fa}$). This is Autissier's Théorème 1.1. Gaudron and
Rémond restate it as their Théorème 3.1 in the normalization $h(A) = h_F(A) + \frac{g}{2} \log
\pi$, as $\frac{1}{[K : \mathbb{Q}]} \sum_\sigma \bigl(\frac{\pi}{6 \rho_\sigma^2} + g \log
\rho_\sigma\bigr) \le h(A) + \frac{g}{2} \log \frac{2\pi^2 e}{3g}$.

The proof (Autissier, §3.2, pp. 5–6) adds, over the embeddings $\sigma$,
[Bost's lower bound](bost-lower-bound-by-the-invariant-i.md) $h_F(A) \ge -\frac{g}{2} \log (2\pi^2)
+ \frac{2}{[K : \mathbb{Q}]} \sum_\sigma I(A_\sigma; L_\sigma)$ and the
[lower bound](lower-bound-for-the-invariant-i.md) $2 I(A_\sigma; L_\sigma) \ge \frac{\pi}{6
\rho_\sigma^2} + g \log \rho_\sigma + \frac{g}{2} \log \frac{3g}{\pi e}$; the constants combine as
$-\frac{g}{2} \log(2\pi^2) + \frac{g}{2} \log \frac{3g}{\pi e} = g \log(\kappa \sqrt{g})$.

## Depends on

- [Stable Faltings height](../../stable-faltings-height/faltings-height.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $K$
- [The injectivity diameter of a polarized complex abelian variety](injectivity-diameter-of-a-polarization.md),
  for $\rho(A_\sigma, L_\sigma)$

## Proof depends on

- [Bost's lower bound for the height by Autissier's invariant](bost-lower-bound-by-the-invariant-i.md)
- [Lower bound for Autissier's invariant](lower-bound-for-the-invariant-i.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: Théorème 1.1, p. 1; the definition of $h_{Fa}$, p. 5; the
  proof, §3.2, pp. 5–6. The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, read in the
  version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>: Théorème 3.1, p. 9.
