# Localization by a commuting endofunctor telescope

Let C be presentable and U:C→C preserve colimits, with f:id→U and a coherent homotopy Uf≃fU. Then T=colim_n U^n is an accessible reflective localization. Its local objects are exactly those X for which f_X:X→UX is an equivalence. Accessibility is for the endofunctor T=iL.

## Proof sketch

Colimit preservation and the commuting unit give TU≃UT≃T by cofinal shift. Consequently the two maps T→T² induced by id→T are equivalences. The idempotent-unit recognition criterion gives reflection. Equivalently, for U-local Y, the inverse to Map(UX,Y)→Map(X,Y) sends g to $f_Y^{-1}Ug$, and the unit homotopy proves both inverse identities. Iterating and taking the mapping-space limit gives the universal property of T. The endofunctor T preserves colimits, hence is accessible.

## Depends on

- [Accessible reflective localization](localizations-and-adjoints/accessible-reflective-localization.md)

## Sources

- Robalo, “K-theory and the bridge from motives to noncommutative motives,” Advances in Mathematics 269 (2015), 399–550 — [source edition](https://doi.org/10.1016/j.aim.2014.10.011), Lemma 4.32, exact presentable-category statement.
- Robalo, Théorie homotopique motivique des espaces noncommutatifs, PhD thesis (2014) — [source edition](https://marco-robalo.perso.math.cnrs.fr/these.pdf), Lemma 7.2.17, complete unit/colimit proof, printed pp. 182–184.
