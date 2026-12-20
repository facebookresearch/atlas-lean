# Matrix lemma for polarized abelian varieties

Let $(A, L)$ be a polarized
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over a number field $k$, with $L$ a [polarization](../../rigidity-line-bundles-and-duality/polarization.md) and $\deg_L A
= (L^g)$. For each embedding $\sigma \colon k \hookrightarrow \mathbb{C}$ let $\rho(A_\sigma,
L_\sigma)$ be the
[injectivity diameter](../autissier-matrix-lemma-proof/injectivity-diameter-of-a-polarization.md)
of $(A_\sigma, L_\sigma)$, and let $h(A) = h_F(A) + \frac{g}{2} \log \pi$, with $h_F$ the
[stable Faltings height](../../stable-faltings-height/faltings-height.md). Then

$$\frac{1}{[k : \mathbb{Q}]} \sum_{\sigma \colon k \hookrightarrow \mathbb{C}} \rho(A_\sigma,
L_\sigma)^{-2} \le 11 \max\bigl(1, h(A), \log \deg_L A\bigr).$$

This is Proposition 3.6 of Gaudron and Rémond, their form of Autissier's matrix lemma without the
hypothesis of a principal polarization.

Their proof (p. 10): let $T$ be the left side and assume $T \ge 11 \max(1, \log g!)$. If $L$ is
principal, [Autissier's lower bound for the height by the injectivity
diameters](../autissier-matrix-lemma-proof/height-lower-bound-by-injectivity-diameters.md), in their
normalization (their Théorème 3.1), with the concavity of the logarithm and $T' \ge T \ge 3g/\pi$
for $T'$ the mean of the $\min(\rho(A_\sigma, L_\sigma), \sqrt{\pi/(3g)})^{-2}$, gives $\frac{\pi
T}{6} - \frac{g}{2} \log T \le h(A) + \frac{g}{2} \log \frac{2 \pi^2 e}{3g}$; as $x \mapsto (\log
x)/x$ decreases for $x \ge e$, this gives $c_1(g)\, T \le h(A) + \frac{g}{2} \log \frac{2 \pi^2
e}{3g}$ with

$$c_1(g) = \frac{\pi}{6} - \frac{g}{2} \cdot \frac{\log(11 \max(1, \log g!))}{11 \max(1, \log g!)}.$$

For a general $L$, the mean $T$ does not change under a finite extension of $k$, so the isogeny $f
\colon A \to B$ with $L = f^* M$, $M$ principal and $\deg f = h^0(A, L)$ ([a polarization is the
pullback of a principal polarization](principal-polarization-by-isogeny.md)) may be taken over
$k$; then $h(B) \le h(A) + \frac{1}{2} \log h^0(A, L)$ by Faltings's isogeny estimate, as Gaudron
and Rémond recall it in §2.3, and
$\rho(A_\sigma, L_\sigma)^{-2} \le \rho(B_\sigma, M_\sigma)^{-2}$ by the [behaviour of the
injectivity diameter under an isogeny](injectivity-diameter-under-isogeny.md). With $h^0(A, L) =
\deg_L A / g!$ (Riemann–Roch) this gives $c_1(g)\, T \le c_2(g) \max(1, h(A), \log \deg_L A)$ with

$$c_2(g) = \frac{3}{2} + \frac{\max\bigl(0, \frac{g}{2} \log \frac{2 \pi^2 e}{3g} - \frac{1}{2}
\log g!\bigr)}{\max(1, \log g!)},$$

and the [inequality](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/polarized-matrix-lemma-constant-le.md) $c_2(g) \le 11\, c_1(g)$ concludes.

The same argument with $h(A) = h_F(A) + \frac{g}{2} \log \pi$ gives Théorème 1.1 of Gaudron and
Rémond, the bound $14 \max(1, h_F(A), \log \deg_L A)$ for the same mean (with $14$ in place of
$11$ in $c_1(g)$ and $\pi^3$ in place of $\pi^2$ in $c_2(g)$). Autissier's theorem rests on a lower
bound of Bost for the height by integrals of theta functions, [Bost's lower bound by Autissier's
invariant](../autissier-matrix-lemma-proof/bost-lower-bound-by-the-invariant-i.md), which Gaudron
and Rémond prove in their appendix (§8, p. 34) as their Théorème 8.1.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [The injectivity diameter of a polarized complex abelian variety](../autissier-matrix-lemma-proof/injectivity-diameter-of-a-polarization.md),
  for $\rho(A_\sigma, L_\sigma)$
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h(A)$

## Proof depends on

- [Autissier's lower bound for the height by the injectivity diameters](../autissier-matrix-lemma-proof/height-lower-bound-by-injectivity-diameters.md)
  (Gaudron and Rémond's Théorème 3.1)
- [A polarization is the pullback of a principal polarization by an isogeny](principal-polarization-by-isogeny.md)
  (Lemme 3.5)
- [Injectivity diameter under an isogeny](injectivity-diameter-under-isogeny.md) (Lemme 3.4)
- [Raynaud's estimate for the Faltings height under isogeny](../../stable-faltings-height/raynaud-isogeny-estimate/isogeny-height-estimate.md),
  item 1, for $h(B) \le h(A) + \frac{1}{2} \log \deg f$
- [The stable Faltings height is invariant under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md),
  to define the isogeny over $k$
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for $h^0(A, L) =
  \deg_L A / g!$
- [Comparison of the constants of the polarized matrix lemma](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/polarized-matrix-lemma-constant-le.md), $c_2(g) \le
  11\, c_1(g)$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Théorème 1.1, p. 3; the isogeny estimate they credit to Faltings, §2.3, p. 7; Théorème 3.1 and the
  argument of Proposition 3.2, p. 9; Proposition 3.6 and its proof, with the remark on Théorème
  1.1, p. 10; the appendix, §8, p. 34.
