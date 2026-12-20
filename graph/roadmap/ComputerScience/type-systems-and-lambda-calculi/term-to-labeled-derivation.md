# From typed terms to labeled implicational derivations

For a simply typed term $t$ of type $B$ in an ambient list $\Gamma$ of distinctly labeled declarations, define $G(t)$ to be a natural-deduction tree of the formula corresponding to $B$, under the same list $\Gamma$. Use the assumption and discharge conventions of the translation from labeled derivations to terms.

- A variable $x$ declared as $x:A$ gives an assumption leaf of formula $A$ with label $x$.
- An abstraction $\lambda x^A.v$, with $x$ fresh for $\Gamma$ and $v$ typed under $\Gamma,x:A$, gives an implication introduction over $G(v)$ that discharges all and only the open leaves labeled $x$, even if there are none.
- An application $s\,u$, with $s$ of type $A\to B$ and $u$ of type $A$ under $\Gamma$, gives an implication elimination with $G(s)$ as its major premise and $G(u)$ as its minor premise.

In particular, variable occurrences with distinct labels give leaves with distinct labels even when their types agree.

## Depends on

- [From labeled implicational derivations to typed terms](labeled-derivation-to-term.md)
- [Implicational propositions](simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/is-imp-prop.md)
- [Simple types as implicational propositions](simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/to-prop.md)

## Proof depends on

None.

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, Proofs and Types, Cambridge University Press (1989), 2003 web reprint, §3.5, clauses 1, 4 and 5, and the opening of §3.6.
- P. Wadler, “Propositions as Types,” Communications of the ACM 58(12):75–84 (2015), online appendix V10 (29 November 2014), §§6–7, Figures 1 and 5 and the comparison of their rules.
