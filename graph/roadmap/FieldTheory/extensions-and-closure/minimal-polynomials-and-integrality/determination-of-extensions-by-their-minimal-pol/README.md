# Determination of extensions by their minimal polynomials

Let $E$ and $K$ be extension fields of the same field $F$, with $E/F$ algebraic. Suppose that for each $a\in E$ the minimal polynomial of $a$ over $F$ has at least one root in $K$. Then there exists a field embedding $E\longrightarrow K$ that fixes $F$. The roots in the hypothesis may be found separately: there is no requirement that a preselected root for each $a$ be its image under the embedding. Neither separability nor finite degree is assumed, and $K/F$ need not be algebraic.

## Idea

A global embedding must be compatible across finite subextensions. The root conditions below detect that possibility without fixing an embedding on each of those subextensions separately.

Related reading: [Minimal polynomial of an algebraic element](../../algebraic-extensions-and-degree/minimal-polynomial.md), [Every field has an algebraic closure](../../algebraic-closures/algebraic-closure-existence.md).

## Statements

- [Roots of the minimal polynomials suffice for a field embedding](roots-give-an-embedding.md) — `Field.nonempty_algHom_of_exists_root`.
- [Inclusion of minimal-polynomial sets gives an embedding](inclusion-of-minimal-polynomial-sets.md) — rewrites root existence in terms of minimal polynomials.
- [Transferring polynomials with a root gives an embedding](inclusion-of-root-data.md) — expresses the embedding criterion using vanishing polynomials.
- [An algebraic extension is determined by its set of minimal polynomials](equality-of-minimal-polynomial-sets.md) — turns the comparison into an isomorphism test.
- [Two algebraic extensions with the same polynomial root data are isomorphic](equality-of-root-data.md) — gives the symmetric version of the root-data test.

## Sources

- The mathlib Community, `Mathlib/FieldTheory/Isaacs.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, module introduction and bibliography: the general result follows the reference I. M. Isaacs, *Roots of Polynomials in Algebraic Extensions of Fields*, *Amer. Math. Monthly* **87** (1980), 543–544 (not read; unverified).

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), *Trans. Amer. Math. Soc.* **367** (2015), no. 6, 3955–3980; locators in arXiv:1111.1211v2 (1 July 2014), Lemma 2.6 and Corollaries 2.7–2.8, pp. 7–8, for algebraic fields over their prime fields.
