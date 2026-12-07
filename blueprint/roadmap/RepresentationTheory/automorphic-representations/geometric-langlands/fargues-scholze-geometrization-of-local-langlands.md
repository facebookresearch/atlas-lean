# Fargues–Scholze geometrization of the local Langlands correspondence

The Fargues–Scholze geometrization program recasts the local Langlands correspondence for a $p$-adic reductive group $G(E)$ as geometric Langlands on the Fargues–Fontaine curve, linking $\ell$-adic sheaves on $\mathrm{Bun}_G^{\mathrm{FF}}$ to coherent sheaves on the stack of $L$-parameters via $B_{\mathrm{dR}}^+$-Satake and excursion operators.

Let $E$ be a non-archimedean local field of residue characteristic $p$, let $G$ be a connected reductive group over $E$ with $\ell$-adic Langlands $L$-group ${}^L G = \widehat{G}(\overline{\mathbb{Q}}_\ell) \rtimes W_E$ ($\ell \ne p$), and let $\mathrm{Bun}_G^{\mathrm{FF}}$ be the v-stack of $G$-bundles on the Fargues–Fontaine curve. Denote by $D_{\mathrm{lis}}(\mathrm{Bun}_G^{\mathrm{FF}})$ (with $\overline{\mathbb{Q}}_\ell$-coefficients) the derived category of lisse-étale $\overline{\mathbb{Q}}_\ell$-sheaves on $\mathrm{Bun}_G^{\mathrm{FF}}$ (whose restriction to each basic open stratum $\mathrm{Bun}_G^b \simeq [\ast / J_b(E)]$ recovers the derived category $D(J_b(E), \overline{\mathbb{Q}}_\ell)$ of smooth representations of the inner form $J_b(E)$), and let $Z^1(W_E, \widehat{G}) / \widehat{G}$ denote the moduli stack of continuous $L$-parameters $\varphi \colon W_E \to {}^L G(\overline{\mathbb{Q}}_\ell)$.

**Conjecture (Fargues's categorical local Langlands conjecture and the Fargues–Scholze bridge).**

1. **Categorical local Langlands equivalence (Fargues, ICM 2018; Scholze, ICM 2018).** For a quasi-split connected reductive group $G$ over $E$ with a choice of Whittaker datum, there is a Hecke-equivariant equivalence of $\infty$-categories

    $$D_{\mathrm{lis}}\bigl(\mathrm{Bun}_G^{\mathrm{FF}}, \overline{\mathbb{Q}}_\ell\bigr)^{\omega} \xrightarrow{\;\sim\;} \mathrm{Coh}_{\mathrm{Nilp}}\bigl(Z^1(W_E, \widehat{G}) / \widehat{G}\bigr)$$

    between compact objects in $D_{\mathrm{lis}}(\mathrm{Bun}_G^{\mathrm{FF}})$ (with $\overline{\mathbb{Q}}_\ell$-coefficients) and coherent sheaves with nilpotent singular support on the stack of $L$-parameters, simultaneously encoding the local Langlands correspondences for $G(E)$ and all of its extended pure inner forms $J_b(E)$ ($b \in B(G)_{\mathrm{basic}}$).
2. **Geometric Hecke and excursion mechanism.** Modifying $G$-bundles on $X_{\mathrm{FF}}$ at points of $\mathrm{Div}^1$ produces Hecke correspondences modeled on the $B_{\mathrm{dR}}^+$-affine Grassmannian $\mathrm{Gr}_G^{B_{\mathrm{dR}}^+}$, whose geometric Satake equivalence defines Hecke operators $T_V$ ($V \in \mathrm{Rep}({}^L G)$) with $W_E$-action. Adapting Vincent Lafforgue's excursion operators to $D_{\mathrm{lis}}(\mathrm{Bun}_G^{\mathrm{FF}})$ (with $\overline{\mathbb{Q}}_\ell$-coefficients) produces a canonical morphism from the ring of invariant functions on the stack of $L$-parameters to the Bernstein center $\mathfrak{Z}(G(E))$, attaching a canonical **semisimplified $L$-parameter** $\varphi_\pi^{\mathrm{ss}}$ from $W_E$ to ${}^L G(\overline{\mathbb{Q}}_\ell)$ to every irreducible smooth representation $\pi$ of $G(E)$ (matching classical local Langlands for $\mathrm{GL}_n$).

## Expansion

Break into: (1) construction of the $B_{\mathrm{dR}}^+$-affine Grassmannian $\mathrm{Gr}_G^{B_{\mathrm{dR}}^+}$ (Scholze–Weinstein Berkeley Lectures, Lectures XIX–XX) and its geometric Satake equivalence (Fargues–Scholze, Chapter VI); (2) six-functor formalism for $\ell$-adic sheaves $D_{\mathrm{lis}}(\mathrm{Bun}_G^{\mathrm{FF}})$ (with $\overline{\mathbb{Q}}_\ell$-coefficients) on small v-stacks; (3) geometric Hecke operators $T_V$ on $\mathrm{Bun}_G^{\mathrm{FF}}$ parametrized by $\mathrm{Div}^1 = \mathrm{Spd}(\breve{E})/\varphi^{\mathbb{Z}}$; (4) construction of the moduli stack $Z^1(W_E, \widehat{G})/\widehat{G}$ of $L$-parameters and the spectral action / excursion homomorphism to the Bernstein center $\mathfrak{Z}(G(E))$; and (5) compatibility with the Harris–Taylor / Scholze local Langlands correspondence for $\mathrm{GL}_n$.

## Depends on

- [Fargues–Fontaine curve and classification of G-bundles by B(G)](fargues-fontaine-curve-and-bun-g-classification.md), for the Fargues–Fontaine curve and the stratified v-stack $\mathrm{Bun}_G^{\mathrm{FF}}$
- [Geometric Satake equivalence (Mirković–Vilonen)](geometric-satake-equivalence.md), for the geometric Satake equivalence powering Hecke operators
- [Hecke correspondences, Hecke functors, and Hecke eigensheaves on Bun_G](hecke-correspondences-and-eigensheaves.md), for Hecke correspondences and Hecke eigensheaves
- [Vincent Lafforgue's automorphic-to-Galois correspondence for reductive groups over function fields](../trace-formula-shimura-and-global-langlands/vincent-lafforgue-automorphic-to-galois-function-fields.md), for V. Lafforgue's excursion-operator paradigm
- [Local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/local-langlands-correspondence-for-gl-n.md), for the classical local Langlands correspondence for $\mathrm{GL}_n$

## Proof depends on

- [Fargues–Fontaine curve and classification of G-bundles by B(G)](fargues-fontaine-curve-and-bun-g-classification.md), for identifying sheaves on $\mathrm{Bun}_G^b$ with smooth representations of $J_b(E)$
- [Geometric Satake equivalence (Mirković–Vilonen)](geometric-satake-equivalence.md), for constructing the Hecke action of $\mathrm{Rep}({}^L G)$
- [Vincent Lafforgue's automorphic-to-Galois correspondence for reductive groups over function fields](../trace-formula-shimura-and-global-langlands/vincent-lafforgue-automorphic-to-galois-function-fields.md), for extracting semisimplified parameters from excursion operators

## Sources

- L. Fargues, "La courbe", Proc. ICM Rio de Janeiro 2018, Vol. 2, World Scientific, 2019, pp. 291–319, §4–§5 ([DOI](https://doi.org/10.1142/9789813272880_0055)).
- P. Scholze, "p-adic geometry", Proc. ICM Rio de Janeiro 2018, Vol. 1, World Scientific, 2019, pp. 899–933, §10 ([DOI](https://doi.org/10.1142/9789813272880_0031)).
- P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics Studies 207, Princeton University Press, 2020, Lectures XIX–XXV ([DOI](https://doi.org/10.1515/9780691202150)).
- L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, accepted to appear in Astérisque, Chapters I, VI, VIII, and IX (geometric Satake on $\mathrm{Gr}_G^{B_{\mathrm{dR}}^+}$, excursion operators to the Bernstein center, semisimplified $L$-parameters, and compatibility with $\mathrm{GL}_n$) ([Author PDF](https://www.math.uni-bonn.de/people/scholze/Geometrization.pdf)).
