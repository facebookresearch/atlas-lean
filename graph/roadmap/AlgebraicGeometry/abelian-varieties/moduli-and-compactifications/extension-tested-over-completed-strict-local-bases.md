# Extension tested over completed strict local bases

Let $Y$ be a locally Noetherian scheme, $j:X\hookrightarrow Y$ open, and $\pi:T\to Y$ proper and an isomorphism over $X$. Let $\mathcal E$ be quasi-coherent on $T$. For each $y\in Y\setminus X$ choose a geometric point above it and put $A_y=\widehat{\mathcal O^{\rm sh}_{Y,y}}$, the completion at the maximal ideal of the corresponding strict henselization. Write $T_y'$ and $X_y'$ for the base changes to $\operatorname{Spec}A_y$, not just the fibres, and $\mathcal E_y'$ for the pullback.

If $\Gamma(T_y',\mathcal E_y')\to\Gamma(X_y',\mathcal E_y'|_{X_y'})$ is bijective for every such $y$, then $\pi_*\mathcal E\to j_*(\mathcal E|_X)$ is an isomorphism. In particular restriction is bijective over every open of $Y$.

## Depends on

- [Proper morphisms of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-scheme-morphisms.md)
- [Direct image of a sheaf](../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/the-direct-image-functor-on-sheaves.md)
- [Stalk of a presheaf](../../../Topology/sheaves-on-spaces/stalks-and-points-of-a-topological-site/the-stalk-of-a-presheaf-at-a-point.md)

## Proof depends on

- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for flat base change of global sections on quasi-compact quasi-separated schemes.
- Strict henselization of a Noetherian local ring is Noetherian and faithfully flat over it.
- [Completion of a Noetherian local ring is faithfully flat](../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/kernels-of-evaluation-maps-out-of-adic-completio/faithfully-flat-adic-completion-maximal.md)
- [A faithfully flat tensor factor reflects exactness](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/exactness-before-tensoring.md)
- [The sheaf condition](../../../Topology/sheaves-on-spaces/sheaf-condition-and-gluing-of-sections/the-sheaf-condition-for-presheaves-on-a-space.md), for gluing sections.

## Expansion

Check which completion occurs in the source. On an affine neighbourhood use flat base change first for localizations and then for $A_y$. The inverse image and the open intersection are both quasi-compact and separated over that neighbourhood. Detect bijectivity at stalks and glue. This argument uses base change of sections, not an identification of sections with their adic completion.

## Sources

- K.-W. Lan, *Integral models of toroidal compactifications with projective cone decompositions*, for the extension problem. This is an auxiliary criterion, not a statement of the PEL comparison theorem.
