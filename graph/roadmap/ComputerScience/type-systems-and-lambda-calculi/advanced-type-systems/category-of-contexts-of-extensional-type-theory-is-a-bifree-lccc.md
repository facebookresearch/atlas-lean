# The category of contexts of extensional type theory is a bifree locally cartesian closed category

The category of contexts of Martin-Löf type theory with extensional identity types, a unit type, $\Sigma$-types, $\Pi$-types and one base type, in its cwf presentation, is the bifree locally cartesian closed category on one object.

**Setting.** A *locally cartesian closed category* (lccc) is a category with finite limits in which every slice category is cartesian closed. The 2-category of lcccs has as arrows the functors that preserve the locally cartesian closed structure up to isomorphism and as 2-cells the natural transformations; an lccc is *bifree on one object* when, with a chosen object, it is bi-initial in the 2-category of lcccs with a chosen object.

**Theorem (Castellan, Clairambault and Dybjer).** The category of contexts of the [cwf-calculus](the-cwf-calculus-for-extensional-type-theory.md) $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$ is a bifree lccc on one object.

## Depends on

- [The cwf-calculus for extensional type theory](the-cwf-calculus-for-extensional-type-theory.md)

## Proof depends on

None.

## Expansion

The source transports a bifreeness result for categories with families (cwfs) along a biequivalence. A good expansion has pages for:

- cwfs, pseudo cwf-morphisms (preserving the structure up to isomorphism) and pseudo cwf-transformations (Definitions 3.1, 3.3 and 3.4), democratic cwfs, in which the category of contexts is equivalent to the category of closed types (Definition 4.10), and cwfs supporting extensional identity types, $\Sigma$-types and $\Pi$-types (Definitions 4.1, 4.2 and 4.6);
- the democracy of the term model $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$ (Lemma 4.17) and its bifreeness: it is bi-initial among democratic cwfs supporting $\mathrm I$, $\Sigma$, $\Pi$ and a base type, with morphisms preserving these type formers up to coherent isomorphism (Theorem 4.19);
- the biequivalence between that 2-category of democratic cwfs and the 2-category of lcccs (Clairambault and Dybjer, *Mathematical Structures in Computer Science* 24(6), 2014, as the source cites it), and the fact that biequivalences preserve bi-initiality.

## Remarks

The source's claims beyond the statement above. "There is only one bifree lccc up to equivalence, so in that sense $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$ is the bifree lccc." (§5, p. 29)

## Sources

- Simon Castellan, Pierre Clairambault and Peter Dybjer, *Undecidability of Equality in the Free Locally Cartesian Closed Category (Extended version)*, Logical Methods in Computer Science 13(4:22), 2017, https://doi.org/10.23638/LMCS-13(4:22)2017, read in the journal's typeset version (arXiv:1504.03995v3): §1 (the 2-categories of lcccs and of democratic cwfs, p. 1), Definitions 3.1, 3.3, 3.4, 4.1, 4.2, 4.6 and 4.10, Lemma 4.17 and Theorem 4.19 (p. 21), §4.5 and Theorem 4.25 (p. 29), and §5 (uniqueness up to equivalence and the remark on presentations, p. 29).
