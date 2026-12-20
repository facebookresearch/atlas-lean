# Translation of imperative state to polymorphic linear lambda-calculus

Imperative Algol-like languages with stack-allocated local variables translate soundly into a *polymorphic linear $\lambda$-calculus* by representing commands as linearly threaded state transformers $\forall \alpha.\, \alpha \multimap \alpha$, reducing local-state encapsulation and representation independence directly to linear parametricity.

Under the state-passing linear translation, a store is passed as an abstract linear type parameter $\alpha$ that cannot be duplicated or discarded:

- commands denote polymorphic linear endomorphisms $\llbracket \mathbf{comm} \rrbracket = \forall \alpha.\, \alpha \multimap \alpha$ (so the state is single-threaded and cannot be snapshotted or restored);
- expressions denote state-preserving readers $\llbracket \mathbf{exp}[\tau] \rrbracket = \forall \alpha.\, \alpha \multimap (!\tau \otimes \alpha)$;
- a local variable block $\mathbf{new}\, x\, \mathbf{in}\, C$ instantiates the polymorphic state type with a tensor product $\alpha \otimes \mathrm{Val}$, initializes the new cell, runs $C$, and discards the cell upon block exit.

Because the linear type system forbids duplicating the store parameter $\alpha$ and polymorphism hides the local extension from external procedures, the translation is sound with respect to operational semantics and preserves local-state parametricity equivalences (including representation independence and non-interference).

## Depends on

- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)
- [Parametricity for local variables](parametricity-for-local-variables.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Proof depends on

- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)
- [Parametricity for local variables](parametricity-for-local-variables.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Sources

- J.-Y. Girard, "Linear Logic", *Theoretical Computer Science* 50(1), 1987, pp. 1–101, [DOI 10.1016/0304-3975(87)90045-4](https://doi.org/10.1016/0304-3975(87)90045-4), Sections 1–5.
- M. Hasegawa, "Linearly Used Effects: Monadic and CPS Transformations into the Linear Lambda Calculus", *Proceedings of FLOPS 2002*, LNCS 2441, Springer, 2002, pp. 167–182, [DOI 10.1007/3-540-45788-7_10](https://doi.org/10.1007/3-540-45788-7_10), Sections 2–4.
