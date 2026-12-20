# Mean of the inverse squares of the essential minima

Let $(A, L)$ be a polarized
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over a number field $k$, with $L$ a [polarization](../../rigidity-line-bundles-and-duality/polarization.md), $\deg_L A =
(L^g)$ and [degree ratio](degree-ratio.md) $x$. Let $\delta(A_\sigma, L_\sigma)$ be the
[essential minimum](essential-minimum.md) of $(A_\sigma, L_\sigma)$ for each embedding $\sigma
\colon k \hookrightarrow \mathbb{C}$, and $h(A) = h_F(A) + \frac{g}{2} \log \pi$, with $h_F$ the
[stable Faltings height](../../stable-faltings-height/faltings-height.md). Then

$$\frac{\sqrt{3}}{2}\, x \le \frac{1}{[k : \mathbb{Q}]} \sum_{\sigma \colon k \hookrightarrow
\mathbb{C}} \delta(A_\sigma, L_\sigma)^{-2} \le 23\, g^{2g+6}\, x \max\bigl(1, h(A), \log \deg_L
A\bigr).$$

This is Corollaire 4.6 of Gaudron and Rémond. Their proof (p. 13): the lower bound is the [upper
bound for an avoidance minimum](avoidance-minimum-upper-bound.md), with $x(B) \ge x$. For the upper
bound, $\rho(A_\sigma, L_\sigma) \le \delta(A_\sigma, L_\sigma)$, so if $x \ge 11 / (23 g^{2g+6})$
the [matrix lemma for polarized abelian
varieties](matrix-lemma-for-polarized-abelian-varieties.md) concludes. Otherwise $g = 1$ or $x \le
11 / (23 g^{2g+6}) \le 1/2141$; choose for each $\sigma$ an abelian subvariety $B[\sigma]$ of
$A_\sigma$ with $x(B[\sigma]) = x$, so that $\xi_\sigma = 1$, $\deg_{L_\sigma} B[\sigma] \le \deg_L
A$ and $\delta(A_\sigma, L_\sigma)^{-2} \le \delta(A_\sigma, L_\sigma, B[\sigma])^{-2}$, and apply
the [key theorem](key-theorem.md) with the constant $23$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [The degree ratio of a polarized abelian variety](degree-ratio.md), for $x$
- [Avoidance and essential minima](essential-minimum.md)
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h(A)$

## Proof depends on

- [Upper bound for an avoidance minimum](avoidance-minimum-upper-bound.md) (Proposition 4.4)
- [Matrix lemma for polarized abelian varieties](matrix-lemma-for-polarized-abelian-varieties.md)
  (Proposition 3.6)
- [The key theorem: avoidance minima at every embedding](key-theorem.md) (Théorème 4.5)

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Corollaire 4.6 and its proof, p. 13.
