# The key theorem: avoidance minima at every embedding

Let $(A, L)$ be a polarized
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over a number field $k$, with $L$ a [polarization](../../rigidity-line-bundles-and-duality/polarization.md), $\deg_L A =
(L^g)$, and $x$ its [degree ratio](degree-ratio.md). For each embedding $\sigma \colon k
\hookrightarrow \mathbb{C}$ let $B[\sigma]$ be an abelian subvariety of $A_\sigma$ different from
$A_\sigma$, such that $B[\sigma]$ and $B[\bar\sigma]$ correspond through the isomorphism $f \colon
\overline{A_\sigma} = A_{\bar\sigma} \to A_\sigma$ of [complex
conjugation](complex-conjugation-isometry.md). Put

$$\delta_\sigma = \delta(A_\sigma, L_\sigma, B[\sigma]) \qquad \text{and} \qquad \xi_\sigma =
\Bigl(\frac{x}{x(B[\sigma])}\Bigr)^{\operatorname{codim} B[\sigma]},$$

with $\delta(A_\sigma, L_\sigma, B[\sigma])$ the [avoidance minimum](essential-minimum.md) of
$B[\sigma]$. Let $h(A) = h_F(A) + \frac{g}{2} \log \pi$, with $h_F$ the
[stable Faltings height](../../stable-faltings-height/faltings-height.md). Then

$$\frac{1}{[k : \mathbb{Q}]} \sum_{\sigma \colon k \hookrightarrow \mathbb{C}} \Bigl(\frac{\xi_\sigma}
{\delta_\sigma}\Bigr)^2 \le 131\, g^{2g+6}\, x \max\Bigl(1, h(A), \log \deg_L A, \frac{1}{[k :
\mathbb{Q}]} \sum_{\sigma \colon k \hookrightarrow \mathbb{C}} \log \deg_{L_\sigma}
B[\sigma]\Bigr).$$

If $g = 1$ or $x \le 1/2141$, the constant $131$ can be replaced by $23$.

This is Théorème 4.5 of Gaudron and Rémond, their key theorem. The condition on the $B[\sigma]$
gives $\delta_{\bar\sigma} = \delta_\sigma$ and $\xi_{\bar\sigma} = \xi_\sigma$.

## Expansion

This node is still to be broken down. The proof is a transcendence argument in the periodic case of
linear forms in logarithms, after the method of Gel'fond and Baker in the variant of Philippon and
Waldschmidt that extrapolates on derivations, with an auxiliary section in place of an auxiliary
function (§4.4, p. 14). A good expansion states and links, following Gaudron and Rémond:

- the first reductions (§4.3, pp. 13–14): the case $g = 1$, which follows from the [matrix lemma for
  polarized abelian varieties](matrix-lemma-for-polarized-abelian-varieties.md), and the
  invariance of the statement under finite extensions of $k$;
- §6.1 (pp. 16–17): cubist metrics on $L_\sigma$, Moret-Bailly models of $(A, L)$, the adelic hermitian bundles
  $\overline{H_n}$ of global sections of $L^{\otimes n}$ and Bost's formula for their slope,
  and the relation between the cubist norm of a section and its theta
  function;
- §6.2 (p. 17): the parameters $n$, $T$, $\theta = (\log 2)/\pi$, $\varepsilon_\sigma = (6 \sqrt2 -
  8) g^{-g} \xi_\sigma$, $T_\sigma$, and Proposition 6.1, from Nakamaye's multiplicity estimate;
- §6.3 (pp. 18–19): the twisted adelic bundle $\overline{H_{n,\alpha}}$ (Définition 6.2), the Cauchy
  inequality of Lemme 6.3, Gromov's lemma and the lower bound of
  Proposition 6.4 for its slope;
- §6.4 (pp. 19–20): the rank estimate of Proposition 6.5;
- §6.5 (p. 20): the Siegel lemma of Bombieri and Vaaler and the auxiliary section of Proposition
  6.6;
- §6.6 (pp. 20–21): analytic extrapolation through the [analytic interpolation
  lemma](analytic-interpolation.md), the algebraic jets of sections, and Proposition 6.7, which uses
  the [lower bound for an avoidance minimum](avoidance-minimum-lower-bound.md);
- §6.7 (p. 22): the height of the first nonzero jet, with the integrality of jets at the finite
  places;
- §6.8 (pp. 22–24): Bost's bound for the maximal slope of symmetric powers, the main
  inequality (14), the [elementary bound for a quadratic inequality](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/le-of-sub-mul-sqrt-le.md), and
  Proposition 6.8, which bounds $\aleph_1$ with the [maximal slope of the cotangent
  space](maximal-slope-of-the-cotangent-space.md) and the matrix lemma, followed by the numerical
  estimates for $x \le 1/2141$ and for $x \le 1/\sqrt{2}$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [The degree ratio of a polarized abelian variety](degree-ratio.md), for $x$ and $x(B[\sigma])$
- [Avoidance and essential minima](essential-minimum.md), for $\delta_\sigma$
- [Complex conjugation is an antilinear isometry of the tangent spaces](complex-conjugation-isometry.md),
  for the isomorphism $f$
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h(A)$

## Proof depends on

- [Matrix lemma for polarized abelian varieties](matrix-lemma-for-polarized-abelian-varieties.md),
  for the case $g = 1$ and in Proposition 6.8
- [Maximal slope of the cotangent space of a polarized abelian variety](maximal-slope-of-the-cotangent-space.md),
  in Proposition 6.8
- [Lower bound for an avoidance minimum](avoidance-minimum-lower-bound.md), in Proposition 6.7
- [Analytic interpolation lemma](analytic-interpolation.md), in §6.6
- [An elementary bound for a quadratic inequality](../../../../Analysis/inequalities/numerical-bounds-of-the-gaudron-r-mond-period-th/le-of-sub-mul-sqrt-le.md), in §6.8
- [The stable Faltings height is invariant under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md),
  for the reduction to a finite extension of $k$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Théorème 4.5, p. 13; §4.3, pp. 13–14; §4.4, p. 14; the proof, §§6.1–6.8, pp. 16–24.
