# The labeled implicational translations are mutually inverse

Fix an ambient list $\Gamma$ of distinctly labeled declarations and an implicational formula $B$. Let $F$ translate labeled derivations into typed terms and $G$ translate typed terms into labeled derivations. For every derivation $D$ of $B$ under $\Gamma$ and every term $t$ of the corresponding type under $\Gamma$, both round trips agree with their inputs: $G(F(D))=D$ and $F(G(t))=t$. Equality allows capture-avoiding renaming of a discharged label and its leaves, or of a bound variable and its occurrences. The list $\Gamma$, its free labels, and the conclusion are unchanged.

## Depends on

- [From labeled implicational derivations to typed terms](labeled-derivation-to-term.md)
- [From typed terms to labeled implicational derivations](term-to-labeled-derivation.md)
- [Implicational propositions](simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/is-imp-prop.md)
- [Simple types as implicational propositions](simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/to-prop.md)

## Proof depends on

None.

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, Proofs and Types, Cambridge University Press (1989), 2003 web reprint, §3.5, clauses 1, 4 and 5, and the bijection at the opening of §3.6.
