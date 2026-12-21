# The combinators $K$ and $K^*$ have the same translation

**The combinators $K$ and $K^*$ have the same translation.** Assume equality of base types is
decidable. For every simple type $A$ and every theory, `Tm.toDerivation` translates the closed
terms $\lambda x.\, \lambda y.\, x$ and $\lambda x.\, \lambda y.\, y$ of type $A \to A \to A$
into the same natural-deduction derivation: their two hypotheses of type $A$ become one
hypothesis of a finite set.
