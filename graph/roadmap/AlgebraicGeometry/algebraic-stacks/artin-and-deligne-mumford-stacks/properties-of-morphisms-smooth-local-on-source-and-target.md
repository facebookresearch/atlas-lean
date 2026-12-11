# Properties of morphisms of algebraic stacks smooth-local on source and target

A property $\mathcal{P}$ of morphisms of algebraic spaces that is smooth-local on the source and target extends unambiguously to all morphisms of algebraic stacks $f \colon \mathcal{X} \to \mathcal{Y}$, and an étale-smooth-local property extends to all DM morphisms.

Let $\mathcal{P}$ be a property of morphisms of algebraic spaces that is **smooth-local on source and target** (such as being flat, smooth, locally of finite type, locally of finite presentation, or syntomic). Let $f \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of algebraic stacks over $S$, and consider $2$-commutative diagrams with $U, V$ algebraic spaces, smooth vertical arrows $a \colon U \to \mathcal{X}$ and $b \colon V \to \mathcal{Y}$, and a horizontal morphism $h \colon U \to V$.

**Theorem (Stability smooth-locally on source and target).**

**Smooth-local properties (`Tag 06FM`).** The following conditions are equivalent: (a) for every diagram as above in which $U \to \mathcal{X} \times_{\mathcal{Y}} V$ is smooth, the morphism $h \colon U \to V$ has property $\mathcal{P}$; and (b) there exists at least one diagram as above with $a \colon U \to \mathcal{X}$ surjective such that $h \colon U \to V$ has property $\mathcal{P}$. When $\mathcal{X}$ and $\mathcal{Y}$ are algebraic spaces, this agrees with $f$ having property $\mathcal{P}$ as a morphism of algebraic spaces; when $\mathcal{P}$ is also preserved under base change and fppf-local on the target, it agrees on representable morphisms with base-change testing.

**Étale-smooth-local properties for DM morphisms (`Tag 0CIF`).** If $\mathcal{P}$ is étale-smooth-local on source and target (such as being étale, unramified, or locally quasi-finite) and $f \colon \mathcal{X} \to \mathcal{Y}$ is a DM morphism of algebraic stacks, the analogous equivalence holds over diagrams where $b \colon V \to \mathcal{Y}$ is smooth and $U \to \mathcal{X} \times_{\mathcal{Y}} V$ is étale.

## Depends on

- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](two-fiber-products-of-algebraic-stacks.md)
- [Smooth-local properties of algebraic stacks](properties-of-algebraic-stacks-smooth-local.md)
- [Characterization of Deligne–Mumford stacks by unramified diagonal](deligne-mumford-characterization-by-unramified-diagonal.md)

## Proof depends on

- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](two-fiber-products-of-algebraic-stacks.md)
- [Smooth groupoid presentation of an algebraic stack](smooth-groupoid-presentation-of-an-algebraic-stack.md)
- [Characterization of Deligne–Mumford stacks by unramified diagonal](deligne-mumford-characterization-by-unramified-diagonal.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 06FM](https://stacks.math.columbia.edu/tag/06FM)) and Lemma ([Tag 0CIF](https://stacks.math.columbia.edu/tag/0CIF)).
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, §4.14.
