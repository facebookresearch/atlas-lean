# Felleisen–Hieb: syntactic theories of control and state

Control operators and assignment can be added to the call-by-value calculus as ordinary reduction rules: the resulting calculi are confluent and their equational theories are sound and complete for the corresponding evaluators.

**Theorem (Felleisen and Hieb, 1992).** Let $\lambda_v \mathcal{C}$ be the call-by-value lambda calculus extended with the control operator $\mathcal{C}$ and the computational rules for capturing the current evaluation context, and let $\lambda_v \sigma$ be its extension with assignable variables and the rules for creating, reading and updating bindings. Both calculi are confluent, both admit a standard reduction relation that coincides with the deterministic evaluator obtained by decomposing a program into an evaluation context and a redex, and both are sound and complete for operational equivalence of answers: for closed programs $M$ and answers $A$, the evaluator maps $M$ to $A$ if and only if $M = A$ is derivable in the calculus.

## Expansion

A formalization fixes the syntax of evaluation contexts, defines the control and state rules as context-sensitive contractions, and proves a Church-Rosser theorem for the resulting notion of reduction, typically by a parallel-reduction or by a development-based argument that accounts for the context capture rule. Standardization then identifies the leftmost standard reduction with the evaluator.

For the state calculus, the formalization has to make the scope of assignable variables explicit and show that the rules commute with the usual $\beta_v$ steps, so that confluence survives the addition of side effects.

Key unstated prerequisites needed before this node is ready for formalization:

- Evaluation contexts and the decomposition lemma that factors a non-value program uniquely into a context and a redex.
- The control rules for capturing and reinstating evaluation contexts, with their residual theory.
- Standard reduction sequences for the extended calculi and the proof that they implement the evaluator.

## Depends on

- [Type safety of exceptions and continuations, and Griffin's correspondence](../../type-systems-and-lambda-calculi/type-soundness/type-safety-of-exceptions-and-continuations-and.md)
- [Callcc has the type of Peirce's law](../../type-systems-and-lambda-calculi/callcc-and-type-safety/peirce.md)

## Proof depends on

- [Type safety of exceptions and continuations, and Griffin's correspondence](../../type-systems-and-lambda-calculi/type-soundness/type-safety-of-exceptions-and-continuations-and.md)
- [Callcc has the type of Peirce's law](../../type-systems-and-lambda-calculi/callcc-and-type-safety/peirce.md)
- [Plotkin's simulation theorem, big-step form](cps-simulation.md)

## Sources

- M. Felleisen and R. Hieb, The revised report on the syntactic theories of sequential control and state, Theoretical Computer Science 103(2) (1992), 235–271, [https://doi.org/10.1016/0304-3975(92)90014-7](https://doi.org/10.1016/0304-3975(92)90014-7) (main theorems).
