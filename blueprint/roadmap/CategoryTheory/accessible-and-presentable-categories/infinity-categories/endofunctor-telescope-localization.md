# Localization by a commuting endofunctor telescope

Let $\mathcal C$ be presentable and $U\colon\mathcal C\to\mathcal C$ preserve colimits, with $f\colon\operatorname{id}\to U$ and a coherent homotopy $Uf\simeq fU$. Then $T=\operatorname{colim}_n U^n$ is an accessible reflective localization. Its local objects are exactly those $X$ for which $f_X\colon X\to UX$ is an equivalence. Accessibility is for the endofunctor $T=iL$.

## Proof sketch

Colimit preservation and the commuting unit give $TU\simeq UT\simeq T$ by cofinal shift. Consequently the two maps $T\to T^2$ induced by $\operatorname{id}\to T$ are equivalences. The idempotent-unit recognition criterion gives reflection. Equivalently, for $U$-local $Y$, the inverse to $\operatorname{Map}(UX,Y)\to\operatorname{Map}(X,Y)$ sends $g$ to $f_Y^{-1}Ug$, and the unit homotopy proves both inverse identities. Iterating and taking the mapping-space limit gives the universal property of $T$. The endofunctor $T$ preserves colimits, hence is accessible.

## Depends on

- [Accessible reflective localization](localizations-and-adjoints/accessible-reflective-localization.md)

## Sources

- Robalo, “K-theory and the bridge from motives to noncommutative motives,” Advances in Mathematics 269 (2015), 399–550 — [source edition](https://doi.org/10.1016/j.aim.2014.10.011), Lemma 4.32 (localization of a presentable category).
- Robalo, Théorie homotopique motivique des espaces noncommutatifs, PhD thesis (2014) — [source edition](https://marco-robalo.perso.math.cnrs.fr/these.pdf), Lemma 7.2.17, pp. 182–184 (proof using the unit and the colimit).
