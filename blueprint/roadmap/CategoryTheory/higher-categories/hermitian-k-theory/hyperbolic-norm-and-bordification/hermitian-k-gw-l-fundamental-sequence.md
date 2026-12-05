# The entire K-GW-L fundamental sequence

For each small Poincaré $\infty$-category $(\mathcal C,Q)$ there is a natural fibre sequence of spectra
$$K(\mathcal C)_{hC_2}\xrightarrow{\mathrm{hyp}}GW(\mathcal C,Q)\xrightarrow{\mathrm{bord}}L(\mathcal C,Q).$$
Here $K$ is the connective algebraic $K$-theory of the underlying stable category with its duality action, $GW$ and $L$ are the Grothendieck–Witt and $L$-theory spectra, and $\mathrm{hyp}$ is the orbit map induced by hyperbolisation. The forgetful and bordism maps give a cartesian square with $GW\to L$ on top and $K^{hC_2}\to K^{tC_2}$ below, and the map on horizontal fibres identifies with the identity of $K_{hC_2}$.

## Proof sketch

Apply the additive Tate square to $GW$. The equivariant hyperbolic comparison identifies its hyperbolisation with connective $K$. The map $GW_{\mathrm{bord}}\to L$ is an equivalence on negative groups by the shifted bordism computation and on all groups by bordism shift delooping.

## Depends on

- [The Grothendieck-Witt spectrum of a Poincare category](../grothendieck-witt-spectrum.md)
- [The L-theory spectrum of a Poincare category](../l-theory-spectrum.md)

## Proof depends on

- [The equivariant hyperbolic GW and K comparison](equivariant-hyperbolic-grothendieck-witt-k.md)
- [The full fundamental Tate square of an additive invariant](additive-hermitian-fundamental-tate-square.md)
- [Rho form spaces satisfy Verdier localization](../rho-and-l-theory/rho-kan-verdier-localization.md)
- [The rho L-theory space](../rho-and-l-theory/rho-l-theory-space.md)
- [Space and spectrum invariants under bordism invariance](bordism-invariant-space-spectrum-equivalence.md)
- [Negative Grothendieck–Witt groups are shifted bordism groups](../grothendieck-witt-delooping/grothendieck-witt-negative-bordism-groups.md)
- [Metabolic boundary stabilization is bordification](../rho-and-l-theory/stabilization-is-bordification.md)

## Expansion

1. Identify L with the bordification of GW by the rho localization theorem and the shifted negative-group comparison, extending to all groups by the shift delooping. Apply the fundamental Tate square to GW and identify its hyperbolic term equivariantly with connective K.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Theorem 4.4.11 and Corollary 4.4.13 with proofs, pp. 106–107.
