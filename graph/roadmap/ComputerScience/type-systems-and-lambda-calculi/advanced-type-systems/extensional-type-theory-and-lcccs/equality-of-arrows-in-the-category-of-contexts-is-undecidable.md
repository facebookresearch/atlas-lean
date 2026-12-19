# Equality of arrows in the category of contexts of extensional type theory is undecidable

Equality of arrows in the category of contexts of the cwf presentation of extensional type theory, that is, derivable equality of substitutions, is undecidable.

**Theorem (Castellan, Clairambault and Dybjer).** Let $\mathcal C$ be the [category of contexts](term-model-and-category-of-contexts-of-the-cwf-calculus.md) of the [cwf-calculus](the-cwf-calculus-for-extensional-type-theory.md) $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$: its objects are the derivable contexts modulo derivable context equality and its arrows from $\Gamma$ to $\Delta$ are the derivable substitutions $\Gamma \vdash \gamma : \Delta$ modulo derivable equality $\Gamma \vdash \gamma = \gamma' : \Delta$. Fix a standard Gödel numbering of the raw contexts and substitutions of $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$, a computable injection into $\mathbb N$ with decidable range. Then no [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) predicate on quadruples $(\Gamma, \Delta, \gamma, \gamma')$ of encoded raw contexts and substitutions agrees with derivability of $\Gamma \vdash \gamma = \gamma' : \Delta$, that is, with $\gamma$ and $\gamma'$ being the same arrow of $\mathcal C$, on every quadruple for which $\Gamma \vdash \gamma : \Delta$ and $\Gamma \vdash \gamma' : \Delta$ are derivable.

## Depends on

- [The cwf-calculus for extensional type theory](the-cwf-calculus-for-extensional-type-theory.md)
- [The term model and category of contexts of the cwf-calculus](term-model-and-category-of-contexts-of-the-cwf-calculus.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Type inhabitation and judgmental equality in Martin-Löf type theory are undecidable](inhabitation-and-equality-in-martin-lof-type-theory-are-undecidable.md)

## Remarks

The source's claims beyond the statement above. "The remainder of the paper will show that the category of contexts of the resulting fragment of Martin-Löf type theory is bifree in the 2-category of lcccs (Theorem 4.25). Our main result follows: Theorem 2.3. Equality of arrows in the bifree lccc on one object is undecidable." (§2, p. 4.) This form rests on Theorem 4.25; see the [bifreeness page](bifreeness-of-the-category-of-contexts-of-extensional-type-theory.md). "However, note that the undecidability statement is only about our particular presentation of the bifree lccc, and not about an arbitrary one. We could introduce a notion of recursively presented lccc and ask the more general question whether an arbitrary such recursively presented bifree lccc has undecidable equality, but we will leave that for future work." (§5, p. 29.)

## Sources

- Simon Castellan, Pierre Clairambault and Peter Dybjer, *Undecidability of Equality in the Free Locally Cartesian Closed Category (Extended version)*, Logical Methods in Computer Science 13(4:22), 2017, https://doi.org/10.23638/LMCS-13(4:22)2017, read in the journal's typeset version (arXiv:1504.03995v3): Theorem 2.3 and the paragraph before it (p. 4) and §5 (the remark that the statement concerns this particular presentation, p. 29).
