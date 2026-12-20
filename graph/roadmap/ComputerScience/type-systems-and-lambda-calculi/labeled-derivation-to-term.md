# From labeled implicational derivations to typed terms

Use the same atoms for implicational formulas and simple types, reading implication as the function arrow on the type side. An ambient context $\Gamma$ is a finite, possibly empty list of declarations $x:A$ with pairwise distinct integer labels $x$; the formulas $A$ may repeat. The list records which labels are available, not how often they are used. Define $F$ on finite natural-deduction trees under $\Gamma$ by the following clauses, which exhaust the implicational rules.

- An assumption leaf of formula $A$ labeled $x$, for an entry $x:A$ of $\Gamma$, gives the variable $x$ of type $A$.
- An implication introduction over a body derivation $P$ of $B$ under $\Gamma,x:A$, with $x$ fresh for $\Gamma$, gives $\lambda x^A.\,F(P)$ of type $A\to B$ under $\Gamma$. The introduction discharges precisely the open leaves labeled $x$ in $P$, including the case of no such leaves. Here $\Gamma,x:A$ appends the declaration to the list.
- An implication elimination with major premise $P$ of $A\to B$ and minor premise $Q$ of $A$, both under $\Gamma$, gives $F(P)\,F(Q)$ of type $B$ under $\Gamma$.

A bound label may be renamed together with the occurrences bound by its introduction or abstraction, without capturing any free occurrence. Free labels retain their names and declarations.

## Depends on

- [Implicational propositions](simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/is-imp-prop.md)
- [Simple types as implicational propositions](simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/to-prop.md)

## Proof depends on

None.

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, Proofs and Types, Cambridge University Press (1989), 2003 web reprint, §§3.1.1–3.1.2 and §3.5, clauses 1, 4 and 5.
- P. Wadler, “Propositions as Types,” Communications of the ACM 58(12):75–84 (2015), online appendix V10 (29 November 2014), §§6–7, Figures 1 and 5.
