# The full additive surgery equivalence

For an additive functor $F:\mathrm{Cat}^{\mathrm p}_\infty\to\mathcal S$, a Poincaré $\infty$-category $(\mathcal C,Q)$, and $X\in F(\mathcal C,Q)$, the surgery transformation at $(\mathcal C,Q)$ induces an equivalence $s_X^F:\mathrm{Cob}^F(\mathcal C,Q^{[-1]})_{X/}\simeq\mathrm{Surg}^F_X(\mathcal C,Q)$ of associated $\infty$-categories.

## Proof sketch

Apply $F$ to the transformation $s:\mathrm{dec}(\mathcal Q(\mathcal C,Q))\to\mathrm{Pair}(\mathrm{Met}(\mathcal C,Q)^{\Delta^\bullet})$ of Corollary 2.4.9, over the constant-diagram map from $(\mathcal C,Q)$. Definition 2.3.2 identifies $\mathrm{Cob}^F(\mathcal C,Q^{[-1]})$ with the category associated to $F\mathcal Q(\mathcal C,Q)$, whose degree-zero space is $F(\mathcal C,Q)$. Lemma 2.1.2 identifies the undercategory with the category associated to its Segal slice at $X$. On the right, the pullback over $X$ gives Definition 2.4.10 after passing to associated categories.

For $F=\mathrm{Pn}$ the Segal spaces are complete. For general additive $F$, the cartesian fibration supplied by the independent additivity theorem gives an isofibration after taking the Segal slice at zero. Lemma 2.1.1 then permits passage to associated categories in this pullback.

## Depends on

- [Surgery categories for an additive invariant](additive-functor-surgery-category.md)
- [Pairing and metabolic cotensor comparison](../algebraic-surgery-and-null-diagrams/pairing-metabolic-comparison.md)
- [The algebraic cobordism infinity-category](../hermitian-diagrams-and-cobordism/algebraic-cobordism-infinity-category.md)
- [Shifting a Poincaré structure](../duality-and-forms/shifted-poincare-structure.md)

## Proof depends on

- [Pullbacks and associated categories of Segal spaces](segal-isofibration-pullback-comparison.md)
- [Segal slices from decalage](segal-decalage-slice-comparison.md)
- [Bicartesian fibrations of cobordism categories](../hermitian-additivity/cobordism-bicartesian-fibration.md)

## Expansion

1. Retain the independent full additivity/bicartesian-fibration proof and the actual Segal completion/isofibration model. The theorem does not follow from unqualified completion preserving pullbacks.

## Sources

- Calmès et al., *Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity*, Acta Mathematica 235 (2025), 149–400 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1), Definition 2.3.2 (p. 231), Corollary 2.4.9 (p. 243), Definition 2.4.10 and Corollary 2.4.11 (pp. 244–245); [author edition, arXiv:2009.07224v5](https://arxiv.org/pdf/2009.07224v5), Lemma 2.1.2, Definition 2.3.2 and Corollary 2.4.9 through Corollary 2.4.11 (pp. 44–45, 49, 56–57).

Both editions print $X\in F(\mathcal C,Q^{[1]})$ together with the unshifted target $\mathrm{Surg}_X^F(\mathcal C,Q)$. The proof instead takes the pullback at $Q^{[1]}$. With the printed left-hand convention $\mathrm{Cob}^F(\mathcal C,Q)$, Definitions 2.3.2 and 2.4.10 therefore require the transformation at $(\mathcal C,Q^{[1]})$ and target $\mathrm{Surg}_X^F(\mathcal C,Q^{[1]})$. The statement above names that shifted form $Q$.
