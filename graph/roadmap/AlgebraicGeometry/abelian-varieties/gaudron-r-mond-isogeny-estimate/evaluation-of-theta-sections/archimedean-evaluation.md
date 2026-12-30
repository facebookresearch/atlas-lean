# Evaluation of a theta section at an archimedean place

Use the hypotheses and notation of the [local norm quotient](local-norm-quotient.md). In
particular, $L$ is the fixed symmetric representative of the principal polarization on $A$,
$x$ lies off its divisor, and the Moret-Bailly model over $\mathcal O_{K'}$ gives the norms on
$H = H^0(A_{K'},L_{K'})$ and on $\overline M = \epsilon_x^*\overline{\mathcal L}$.

Let $v$ be an archimedean place of $K'$ and $\sigma \colon K' \hookrightarrow \mathbb C$ any
embedding inducing $v$. Use the period identification for $\sigma|_k$, with reduced matrix
$\tau_\sigma$ and Appell–Humbert data $(H_\sigma,\chi_\sigma)$ for $L_\sigma$. Let
$F_\sigma = F_{\tau_\sigma}$ be the normalized theta function and choose a logarithm
$z_\sigma \in \mathbb C^g$ of the image $x_\sigma$ of $x$ under $\sigma$. Use the Riemann
norm $\lVert z\rVert_{L,\sigma}^2 = H_\sigma(z,z)$ on the tangent space.

## Depends on

- [Archimedean places](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/infinite-place.md)
- [The Riemann form of an ample line bundle is positive definite](../autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md)
- [Local norm quotient for evaluation of a theta section](local-norm-quotient.md)
- [Abelian varieties](../../abelian-schemes/abelian-scheme.md)
- [Base change of an abelian variety](../../stable-faltings-height/field-base-change.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Symmetry of a line bundle](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [Moret-Bailly models](../../theta-height/moret-bailly-models/moret-bailly-model.md)
- [Hermitian vector bundles and pullback](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)
- [The exponential and the lattice of periods](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md)
- [Reduced period matrix](../autissier-matrix-lemma-proof/reduced-period-matrix-of-a-principal-polarization.md)
- [Appell–Humbert data of a line bundle](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md)
- [The form $H_\sigma$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form.md)
- [The semicharacter $\chi_\sigma$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-char.md)
- [The normalized theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/normalized-theta.md)
- [The theta function $\vartheta_\tau$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-theta.md)

## Proof depends on

- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), item 3, for the dimension of $H$
- [Properties of the normalized theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/normalized-theta-properties-of-mem-funda.md), parts 2–3
- [The $L^2$ normalization of $F_\tau$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-norm-sq-normalized-theta.md)

## Expansion

A good expansion states, with a source usable on its own or a Lean proof, the norm at $x_\sigma$ of
the section corresponding to the [theta function
$\vartheta_{\tau_\sigma}$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-theta.md),
its norm in $H \otimes_\sigma \mathbb C$, and the resulting value of $R_v(s,x)$ at an archimedean
place $v$. Gaudron and Rémond treat the archimedean case in the proof of Lemme 8.3, p. 398
(not read; unverified).

## Sources

- É. Gaudron and G. Rémond, [*Théorème des périodes et degrés minimaux d'isogénies*](https://ems.press/journals/cmh/articles/12625),
  Comment. Math. Helv. 89 (2014), 343–403: §§2.4–2.5, pp. 352–353 (Riemann norm and
  theta functions of sections) (not read; unverified), §6.1, pp. 368–369 ($L^2$ norm and formula (3)) (not read; unverified), §8,
  pp. 395–397 (Lemme 8.2 and choice of identifications) (not read; unverified), and the archimedean case in the
  proof of Lemme 8.3, p. 398 (not read; unverified).
