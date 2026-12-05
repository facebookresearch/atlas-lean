# Finite pointed sets determine sifted-colimit functors

A reduced functor F:S_*→Sp_T(n) preserving sifted colimits is the left Kan extension of its restriction to finite pointed sets. It is given by the pointed coend integral_I Map_*(I,X)⊗F(I), with I finite pointed and tensoring over pointed spaces.

## Proof sketch

Every pointed set is a filtered union of finite pointed subsets, and every pointed homotopy type has a simplicial pointed-set realization. Filtered colimits and geometric realizations are sifted, so the restriction determines F. The Kan extension/coend mapping property gives the displayed formula; reducedness removes the constant basepoint contribution.

## Depends on

- [Ind-completion of a small infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/ind-completion.md)
- [Representables generate presheaves under small colimits](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-generated-by-representables.md)
- [The realization–singular unit is a weak equivalence](../../../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/singular-realization-unit-weak-equivalence.md)

## Sources

- Gijs Heuts, Lie algebras and v_n-periodic spaces, Annals of Mathematics 193 (2021), DOI 10.4007/annals.2021.193.1.3 — [source edition](https://arxiv.org/pdf/1803.06325), Proof of Proposition 4.18, finite-pointed projective generation and coend formula, p. 31.
