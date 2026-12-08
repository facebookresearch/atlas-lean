# Recognition by a Lagrangian pairing construction

Let $(\mathcal D,\Phi)$ be a Poincaré $\infty$-category with duality
$D_\Phi\colon\mathcal D^{\mathrm{op}}\to\mathcal D$, and let
$i\colon\mathcal L\hookrightarrow\mathcal D$ be a Lagrangian with right
adjoint $p\colon\mathcal D\to\mathcal L$. Set
$j=D_\Phi i^{\mathrm{op}}\colon\mathcal L^{\mathrm{op}}\hookrightarrow\mathcal D$
and $q=(pD_\Phi)^{\mathrm{op}}\colon\mathcal D\to\mathcal L^{\mathrm{op}}$.
Then $q\dashv j$ and $j(\mathcal L^{\mathrm{op}})=\ker p$. Let
$\Pi=q_!\Phi\in\operatorname{Fun}^{q}(\mathcal L^{\mathrm{op}})$ be the
left Kan extension along $q^{\mathrm{op}}\colon\mathcal D^{\mathrm{op}}\to\mathcal L$,
and let $\eta\colon\Phi\to q^*\Pi$ be its unit. The canonical comparison
$\operatorname{Pair}(\mathcal L^{\mathrm{op}},\Pi)\to(\mathcal D,\Phi)$ is a
Poincaré equivalence over the two hermitian projections $(q,\eta)$ to
$(\mathcal L^{\mathrm{op}},\Pi)$ and $(p,0)$ to $(\mathcal L,0)$.
The underlying equivalence also respects the inclusions of the two ends.
The quadratic functor is given by $\Pi(z)\simeq\Omega\Phi(\Omega jz)$,
not the unshifted restriction $j^*\Phi$.

## Proof sketch

The category of exact sequences with first term in $i\mathcal L$ and last
term in $j\mathcal L^{\mathrm{op}}$ projects equivalently onto $\mathcal D$
by the unit of $q\dashv j$ and $\ker q=i\mathcal L$. The restriction of the
exact-sequence correspondence to these ends identifies with $B_\Pi$.
Applying the quadratic exact-sequence square to $ipx\to x\to jqx$ gives
the defining pullback for the pairing form. The comparison with the unit
$\eta$ identifies this quadratic functor with the indicated Kan extension.

## Depends on

- [Lagrangian subcategories and metabolic Poincaré ∞-categories](lagrangian-subcategory.md)
- [Poincare infinity-categories](../poincare-infinity-category.md)
- [Coherent perfect dualities on stable infinity-categories](../duality-and-forms/coherent-perfect-stable-duality.md)
- [The quadratic structure on a pairing category](hermitian-pairing-quadratic-structure.md)

## Proof depends on

- [The adjoint exact sequence of a Lagrangian](lagrangian-adjoint-exact-sequence.md)
- [The pairing correspondence of exact sequences](../pairing-and-bifibration-constructors/exact-sequence-pairing-correspondence.md)
- [Perfect duality of the pairing quadratic structure](pairing-quadratic-perfect-duality.md)
- [The quadratic Kan extension along the pairing projection](pairing-projection-quadratic-kan-extension.md)
- [A quadratic functor on an exact sequence](../quadratic-structures/quadratic-functor-exact-sequence-square.md)

## Expansion

1. Construct the actual source-native coherent categories and functors and prove the stated comparison; preserve all generic infinity-category, spectrum-model and raw quotient assumptions.

## Sources

- Calmès et al., *Hermitian K-theory for stable infinity-categories I: Foundations*, Selecta Mathematica 29, article 10 (2023), [publication](https://doi.org/10.1007/s00029-022-00758-2). [Author version v3](https://arxiv.org/abs/2009.07223v3), 27 December 2021: the setup just before Proposition 7.3.11, the proposition and its proof, and equations (189)–(191), pp. 158–160.
