# Equality of arrows in the bifree locally cartesian closed category is undecidable

Equality of arrows in the bifree locally cartesian closed category on one object, in its syntactic presentation as the category of contexts of extensional type theory, is undecidable.

**Theorem (Castellan, Clairambault and Dybjer).** Let $\mathcal C$ be the category of contexts of the [cwf-calculus](the-cwf-calculus-for-extensional-type-theory.md) $\mathcal T^{\mathrm I,\mathrm N_1,\Sigma,\Pi}$: its objects are the derivable contexts modulo derivable context equality and its arrows from $\Gamma$ to $\Delta$ are the derivable substitutions $\Gamma \vdash \gamma : \Delta$ modulo derivable equality $\Gamma \vdash \gamma = \gamma' : \Delta$. Then it is undecidable, given contexts $\Gamma$ and $\Delta$ and substitutions $\Gamma \vdash \gamma : \Delta$ and $\Gamma \vdash \gamma' : \Delta$, whether $\Gamma \vdash \gamma = \gamma' : \Delta$ is derivable, that is, whether $\gamma$ and $\gamma'$ are the same arrow of $\mathcal C$.

By the [bifreeness theorem](category-of-contexts-of-extensional-type-theory-is-a-bifree-lccc.md), $\mathcal C$ is a bifree locally cartesian closed category on one object.

## Depends on

- [The cwf-calculus for extensional type theory](the-cwf-calculus-for-extensional-type-theory.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Type inhabitation and judgmental equality in Martin-Löf type theory are undecidable](inhabitation-and-equality-in-martin-lof-type-theory-are-undecidable.md)
- [The category of contexts of extensional type theory is a bifree locally cartesian closed category](category-of-contexts-of-extensional-type-theory-is-a-bifree-lccc.md)

## Remarks

The source's claims beyond the statement above. "However, note that the undecidability statement is only about our particular presentation of the bifree lccc, and not about an arbitrary one. We could introduce a notion of recursively presented lccc and ask the more general question whether an arbitrary such recursively presented bifree lccc has undecidable equality, but we will leave that for future work." (§5, p. 29)

## Sources

- Simon Castellan, Pierre Clairambault and Peter Dybjer, *Undecidability of Equality in the Free Locally Cartesian Closed Category (Extended version)*, Logical Methods in Computer Science 13(4:22), 2017, https://doi.org/10.23638/LMCS-13(4:22)2017, read in the journal's typeset version (arXiv:1504.03995v3): Theorem 2.3 and the paragraph before it (p. 4), Theorem 4.25 (p. 29) and §5 (undecidability of equality in the bifree lccc, and the remark that the statement concerns this particular presentation, p. 29).
