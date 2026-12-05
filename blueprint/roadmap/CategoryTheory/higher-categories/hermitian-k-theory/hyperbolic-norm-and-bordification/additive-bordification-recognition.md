# Recognition of additive bordification

Let $B$ be an endofunctor of additive spectrum-valued Poincaré invariants with $\beta\colon\mathrm{id}\to B$. Assume $B$ preserves colimits, $\beta_F$ is an equivalence for every bordism-invariant $F$, and $B(F_{\mathrm{hyp}})\simeq0$ for every additive $F$. Then $\beta$ exhibits $B$ as reflection into the bordism-invariant additive functors.

## Proof sketch

Apply $B$ and $\beta$ to the fibre sequence $(F_{\mathrm{hyp}})_{hC_2}\to F\to F_{\mathrm{bord}}$. The left term maps to zero because $B$ preserves colimits and kills $F_{\mathrm{hyp}}$; $\beta$ is an equivalence on the right term. The resulting commutative diagram identifies $\beta_F$ with the bordification unit.

## Depends on

- [Bordification of an additive hermitian invariant](../hermitian-additive-bordification.md)
- [The hyperbolic cofiber is additive bordification](../hermitian-bordification-universality.md)
- [The C2 hyperbolisation of an additive invariant](hyperbolisation-of-an-additive-invariant.md)
- [The category of spectra](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)

## Proof depends on

- [Hyperbolic functors are orthogonal to bordism invariants](hyperbolic-bordism-orthogonality.md)
- [The hyperbolic–forgetful composite is the norm](hyperbolic-forgetful-composite-norm.md)
- [The double hyperbolic object is induced](double-hyperbolic-induced-c-two-object.md)

## Expansion

1. Use the natural transformation from the identity and the independently defined bordification. On the fibre of its unit, use the hyperbolic-orbit description and colimit preservation to show vanishing; on the bordism-invariant term use the unit equivalence.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 3.6.9 with proof, p. 91.
