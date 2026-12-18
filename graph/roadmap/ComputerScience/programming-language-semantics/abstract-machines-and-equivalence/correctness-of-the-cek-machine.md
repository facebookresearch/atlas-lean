# Correctness of the CEK machine

For closed terms of the call-by-value lambda calculus (and in particular closed well-typed simply typed terms), the CEK machine with states consisting of a control term, an environment of closures and a continuation, started on the term with the empty environment and the empty continuation, reaches a final state with a value closure $\langle \lambda x.e, \rho\rangle$ if and only if the term evaluates by big-step call-by-value semantics to the value obtained by substituting the environment $\rho$ into $\lambda x.e$. For well-typed terms the machine never gets stuck.

## Depends on

- [Untyped lambda terms for the CEK machine](../cek-machine/tm.md)
- [Well-scoped de Bruijn terms](../../type-systems-and-lambda-calculi/de-bruijn-and-locally-nameless-terms/scoped-at.md)
- [Closures of the CEK machine](../cek-machine/clos.md)
- [Continuations of the CEK machine](../cek-machine/kont.md)
- [States of the CEK machine](../cek-machine/state.md)
- [Transitions of the CEK machine](../cek-machine/step.md)
- [Big-step call-by-value evaluation of untyped lambda terms](untyped-call-by-value-evaluation.md)
- [Typed de Bruijn variables of the simply typed lambda calculus](../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus/var.md)
- [Intrinsically typed terms of the simply typed lambda calculus](../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus/tm.md)
- [Erasure of a typed term to the CEK machine](../cek-machine/to-cek.md)
- [The initial state](../cek-machine/inj.md)
- [Closures that represent closed values](../cek-machine/represents.md)
- [Environments that represent closing substitutions](../cek-machine/env-represents.md)
- [Big-step call-by-value evaluation in the simply typed lambda calculus](../../type-systems-and-lambda-calculi/operational-semantics-of-the-simply-typed-lambda/eval.md)

## Related results

For evaluation to a closure rather than to a term, see
[Call-by-value reduction in the calculus of closures](call-by-value-closure-reduction.md)
and [The CEK machine implements call-by-value closure reduction](cek-closure-correctness.md).

For the simply typed case, see [Correctness on erasures](../cek-machine/correct.md).
For the safety clause, see
[The initial state is typed](../cek-machine/state-ty-inj.md),
[Preservation along runs](../cek-machine/steps.md) and [Progress](../cek-machine/progress.md).

## Expansion

- Define how to decode an untyped value closure by substituting its environment into the abstraction.
- State the equivalence between big-step evaluation of a closed untyped term to a given value and a run returning some closure that decodes to that value.

## Sources

- M. Felleisen and D. P. Friedman, "Control operators, the SECD-machine, and the lambda-calculus", *Formal Description of Programming Concepts III*, North-Holland, 1986 (not read; unverified).
- M. Felleisen, R. B. Findler and M. Flatt, *Semantics Engineering with PLT Redex*, MIT Press, 2009 (not read; unverified).
