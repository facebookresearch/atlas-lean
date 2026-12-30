# Maximal slope of the cotangent space of a polarized abelian variety

Let $(A, L)$ be a polarized
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over a number field $k$, with $L$ a [polarization](../../rigidity-line-bundles-and-duality/polarization.md). Make $t_A$,
the tangent space at the origin, an adelic hermitian vector bundle $\overline{t_A}$ over $k$: at
the finite places through the tangent space of the [Néron model](../../neron-model.md) of $A$, and
at an archimedean place through the norm $\lVert \cdot \rVert_{L,\sigma}$ of the
[Riemann form](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md) of
$L_\sigma$ for an embedding $\sigma$ inducing it. Slopes are taken after a finite extension over
which $A$ has [semistable reduction](../../semistable-reduction-theorem.md), so that they do not
depend on the field. Let $\hat\mu_{\max}$ be the maximal slope, the largest normalized slope of a
nonzero subbundle, and $h(A) = h_F(A) + \frac{g}{2} \log \pi$, with $h_F$ the
[stable Faltings height](../../stable-faltings-height/faltings-height.md). Then, for the dual
$\overline{t_A}^\vee$,

$$\hat\mu_{\max}\bigl(\overline{t_A}^\vee\bigr) \le (g + 1) \Bigl(h(A) + \frac{1}{2} \log h^0(A,
L)\Bigr) + 2 g^5 \log 2.$$

This is Proposition 3.10 of Gaudron and Rémond, after Graftieaux's bound in the principally
polarized case.

## Expansion

The remaining prerequisites for §3.2 of Gaudron and Rémond (pp. 10–11) are:

- adelic hermitian vector bundles over a number field and their normalized and maximal slopes
  $\hat\mu$ and $\hat\mu_{\max}$;
- the slope inequality for a morphism of norm at most $1$ at the finite places;
- the definition of the adelic tangent bundle $\overline{t_A}$;
- independence of its slopes from the choice of field of semistable reduction;
- Lemme 3.7: $g\, \hat\mu(\overline{t_A}) = -h(A) - \frac{1}{2} \log h^0(A, L) + \frac{g}{2} \log
  \pi$;
- Lemme 3.8: for a principal polarization,
  $\hat\mu_{\max}(\overline{t_A}^\vee) \le (g + 1) h(A) + 2 g^5 \log 2$;
- the identity of the Riemann form of $f^* L$ with that of $L$ composed with $df$, so that $df$ is an
  isometry at the archimedean places;
- Lemme 3.9: for an isogeny $f \colon A \to B$ and a polarization $L$ of $B$,
  $\hat\mu_{\max}(\overline{t_{(A, f^* L)}}) \le \hat\mu_{\max}(\overline{t_{(B, L)}})$;
- the comparison of maximal slopes of the **cotangent** bundles for the
  [isogeny to a principally polarized variety](principal-polarization-by-isogeny.md) in
  Proposition 3.10.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Néron model of an abelian variety](../../neron-model.md), for the integral structure of $t_A$
- [Semistable reduction theorem for abelian varieties](../../semistable-reduction-theorem.md), for
  the convention on slopes
- [The Riemann form of an invertible sheaf on a complex abelian variety](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the Riemann form of $L_\sigma$
- [The Riemann form is positive definite exactly for ample sheaves](../autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md),
  for the archimedean norms
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h(A)$

## Proof depends on

- [A polarization is the pullback of a principal polarization by an isogeny](principal-polarization-by-isogeny.md)
  (Lemme 3.5)
- [Complex conjugation is an antilinear isometry of the tangent spaces](complex-conjugation-isometry.md),
  for the norms at conjugate embeddings
- [Degree formula for an isogeny](../../stable-faltings-height/raynaud-isogeny-estimate/degree-formula-for-an-isogeny.md),
  item 2, for $h_F(A)$ as the normalized degree of the line of invariant top forms under
  semistable reduction
- [Covolume of the lattice of periods](covolume-of-the-period-lattice.md), for the factor
  $h^0(A, L)$ in the metric comparison in Lemme 3.7
- [Extension of an isogeny to Néron models](../../stable-faltings-height/raynaud-isogeny-estimate/extension-of-an-isogeny-to-neron-models.md),
  item 1, for the integral map at the finite places in Lemme 3.9
- [Invariance of the stable Faltings height under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md),
  for comparing $h(A)$ over a field of definition of the isogeny
- [Raynaud's estimate for the Faltings height under isogeny](../../stable-faltings-height/raynaud-isogeny-estimate/isogeny-height-estimate.md),
  item 1, for $h(B) \le h(A) + \frac{1}{2} \log \deg f$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  §3.2, the adelic bundle $\overline{t_A}$ and the convention on slopes, pp. 10–11; Lemmes 3.7, 3.8
  and 3.9 and Proposition 3.10 with their proofs, p. 11.
