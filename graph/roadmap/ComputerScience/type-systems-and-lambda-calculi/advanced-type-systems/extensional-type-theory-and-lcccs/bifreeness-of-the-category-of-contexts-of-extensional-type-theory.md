# Bifreeness of the category of contexts of extensional type theory

This node covers whether the category of contexts of a cwf presentation of extensional type theory with extensional identity types, a unit type, $\Sigma$-types, $\Pi$-types and one base type, in which the unit type makes $1.\mathrm N_1$ isomorphic to $1$, is the bifree locally cartesian closed category on one object. The source claims this for its [cwf-calculus](the-cwf-calculus-for-extensional-type-theory.md) $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$, whose rules for $\mathrm N_1$ hold over the empty context only.

**Setting.** A *locally cartesian closed category* (lccc) is a category with finite limits in which every slice category is cartesian closed. The 2-category of lcccs has as arrows the functors that preserve the locally cartesian closed structure up to isomorphism and as 2-cells the natural transformations; an lccc is *bifree on one object* when, with a chosen object, it is bi-initial in the 2-category of lcccs with a chosen object.

## Depends on

- [The cwf-calculus for extensional type theory](the-cwf-calculus-for-extensional-type-theory.md)
- [The term model and category of contexts of the cwf-calculus](term-model-and-category-of-contexts-of-the-cwf-calculus.md)

## Proof depends on

None.

## Expansion

The source transports a bifreeness result for categories with families (cwfs) along a biequivalence. A good expansion first needs a presentation of the unit type, from a source that settles it, under which the context $1.\mathrm N_1$ is isomorphic to the empty context $1$, as the democracy of the term model (Lemma 4.17) uses with the type $\mathrm N_1$ for the empty context. For that presentation it has pages for:

- cwfs, pseudo cwf-morphisms (preserving the structure up to isomorphism) and pseudo cwf-transformations (Definitions 3.1, 3.3 and 3.4), democratic cwfs, in which the category of contexts is equivalent to the category of closed types (Definition 4.10), and cwfs supporting extensional identity types, $\Sigma$-types and $\Pi$-types (Definitions 4.1, 4.2 and 4.6);
- the democracy of the term model of that presentation (as in Lemma 4.17, which the source states for $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$) and its bifreeness: it is bi-initial among democratic cwfs supporting $\mathrm I$, $\Sigma$, $\Pi$ and a base type, with morphisms preserving these type formers up to coherent isomorphism (as the source claims in Theorem 4.19);
- the biequivalence between that 2-category of democratic cwfs and the 2-category of lcccs (P. Clairambault and P. Dybjer, "The biequivalence of locally cartesian closed categories and Martin-Löf type theories", *Mathematical Structures in Computer Science* 24(6), 2014, doi:10.1017/S0960129513000881, the biequivalence $\mathbf{CwF}^{\Sigma,\Pi,\mathrm I}_d \simeq \mathbf{LCC}$ that the source invokes in §4.5, p. 29, to obtain Theorem 4.25), and the fact that biequivalences preserve bi-initiality.

## Remarks

The source's claims beyond the statement above. "Theorem 4.25. The category of contexts of $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$ is a bifree lccc on one object, that is, it is bi-initial in $\mathbf{LCC}_o$." (§4.5, p. 29.) "For $1 \vdash$, we have $\overline{1} = \mathrm N_1 \in \mathrm{Ty}(1)$." (Proof of Lemma 4.17, p. 21.) "There is only one bifree lccc up to equivalence, so in that sense $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$ is the bifree lccc." (§5, p. 29.) Theorem 4.25 is not settled for the rules for $\mathrm N_1$ as printed in §4.3 (p. 19); see issue #51364.

## Sources

- Simon Castellan, Pierre Clairambault and Peter Dybjer, *Undecidability of Equality in the Free Locally Cartesian Closed Category (Extended version)*, Logical Methods in Computer Science 13(4:22), 2017, https://doi.org/10.23638/LMCS-13(4:22)2017, read in the journal's typeset version (arXiv:1504.03995v3): §1 (the 2-categories of lcccs and of democratic cwfs, p. 1), Definitions 3.1, 3.3, 3.4, 4.1, 4.2, 4.6 and 4.10, the rules for $\mathrm N_1$ in §4.3 (p. 19), Lemma 4.17 and Theorem 4.19 (p. 21), §4.5 and Theorem 4.25 (p. 29), and §5 (uniqueness up to equivalence and the remark on presentations, p. 29).
