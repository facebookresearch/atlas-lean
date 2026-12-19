# The λP calculus

First-order dependent types: the system λP of the λ-cube, strong normalization by dependency erasure, the Curry-style variant and its type reconstruction and type checking problems, and undecidable inhabitation.

- [The calculus λP](the-calculus-lambda-p.md)
- [Strong normalization of λP](strong-normalization-of-lambda-p.md)
- [Curry-style λP types exactly the simply typable terms](curry-style-lambda-p-types-exactly-the-simply.md)
- [Type checking in Curry-style λP is undecidable](type-checking-in-curry-style-lambda-p-is.md)
- [Register programs with conditional decrement](register-programs-with-conditional-decrement.md)
- [Halting is undecidable for register programs with conditional decrement](halting-for-register-programs-with-conditional-decrement.md)
- [The λP context of a register program](register-program-context-in-lambda-p.md)
- [Normal inhabitants of register state types](normal-inhabitants-of-register-state-types.md)
- [A register program halts exactly when its initial state type is inhabited](register-program-halting-iff-inhabitation.md)
- [Inhabitation in λP is undecidable](undecidability-of-lambda-p-inhabitation.md)
- [Translating λP into simple types](translating-lambda-p-into-simple-types.md)
- [Subject reduction for Curry-style λP](subject-reduction-for-curry-style-lambda-p.md)
- [Typability of pure terms in a given context of λP is undecidable](typability-in-a-given-context-in-lambda-p.md)

## Two approaches to inhabitation

The register program proof uses full Church-style λP. It represents each instruction by one or two declarations in the context and asks for an inhabitant of the type representing the initial state. Neither the context nor the target requires constructor abstractions, but the implication from inhabitation to halting starts with an arbitrary inhabitant in the full system.

The logical approach instead translates formulas to types and proofs to terms. The key question is conservativity: is a translated type inhabited exactly when the formula is provable? For the underlying decision problem, see [Provability in intuitionistic predicate logic is undecidable](../../../../Logic/first-order-logic/intuitionistic-first-order-logic/undecidable-fragments/intuitionistic-predicate-logic-is-undecidable.md), specifically its clause for the function-free fragment with just $\forall$ and $\to$.

## Sources

- M. Bezem and J. Springintveld, [*A simple proof of the undecidability of inhabitation in λP*](https://doi.org/10.1017/S0956796800001969), *Journal of Functional Programming* 6(5), 1996, p. 757 (alternative via minimal predicate logic), pp. 758–760, Definition 2 and Theorem 4 (direct encoding).
- A. Schubert, P. Urzyczyn and K. Zdanowski, [*On the Mints Hierarchy in First-Order Intuitionistic Logic*](https://lmcs.episciences.org/2623/pdf), *Logical Methods in Computer Science* 12(4:11), 2016, §2, pp. 3–4 (language and proof terms), Theorem 4.5, p. 13, and §7, p. 24 (undecidability already for $\Delta_2$ and hence for the whole fragment).
- Also credited for the logical approach: M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, University of Copenhagen lecture notes, May 1998, §10.6, Example 10.6.1 and the paragraph before Theorem 10.6.2 (not read; unverified). For the fragment, the same notes, Corollary 9.3.8 and the paragraph following it (not read; unverified).
