# Admissible isotropic Poincaré subcategories

Let $(\mathcal C,Q)$ be Poincaré and let $\mathcal L\subseteq\mathcal C$ be full and stable. Write $\mathcal L^\perp$ for the full subcategory of $y$ such that $B_Q(x,y)\simeq 0$ for every $x\in\mathcal L$. The subcategory $\mathcal L$ is isotropic if $Q|_{\mathcal L}\simeq 0$ and the composite
$$\mathcal L^{\mathrm{op}}\hookrightarrow\mathcal C^{\mathrm{op}}\xrightarrow{D_Q}\mathcal C\longrightarrow\mathcal C/\mathcal L^\perp$$
is an equivalence, where the last arrow is the raw Verdier projection. The second condition is equivalent to the inclusion $\mathcal L\hookrightarrow\mathcal C$ admitting a right adjoint $p\colon\mathcal C\to\mathcal L$. Under that condition $\ker p=D_Q(\mathcal L^\perp)$ and $(\mathcal L^\perp)^\perp=\mathcal L$.

## Construction

Under the duality $D_Q$, the subcategory $\mathcal L^\perp$ maps to the right orthogonal of $\mathcal L$, by the formula $B_Q(x,y)\simeq\operatorname{hom}_{\mathcal C}(x,D_Qy)$. That right orthogonal is closed under retracts in $\mathcal C$. Apply the split Verdier orthogonality criterion of CDH II, Appendix A, Corollary A.2.17, to $\mathcal L$ and its right orthogonal.

## Depends on

- [Poincare infinity-categories](../poincare-infinity-category.md)
- [The duality represented by a nondegenerate bilinear functor](../duality-and-forms/represented-bilinear-duality.md)
- [Restriction and Kan extension characterize Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-structure-criterion.md)

## Expansion

1. Identify the dual of the bilinear orthogonal with the right mapping orthogonal. Apply the raw split Verdier criterion to the inclusion and its orthogonal, identifying the right adjoint's kernel and the double orthogonal.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Definition 3.2.1, Lemma 3.2.2 and Remark 3.2.3, pp. 74–75; Corollary A.2.17, pp. 126–127.
