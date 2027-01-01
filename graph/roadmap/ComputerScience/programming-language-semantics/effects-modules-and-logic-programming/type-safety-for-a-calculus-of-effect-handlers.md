# Type safety for a calculus of effect handlers

Consider a fine-grain call-by-value calculus with effect operations $\mathrm{op}$, deep handlers $\{\mathbf{return}\ x \mapsto c_r;\ \mathrm{op}(x; k) \mapsto c_{\mathrm{op}}\}$ and computation types annotated with effect rows, with a small-step semantics in which an operation call is handled by the nearest enclosing handler for it, binding $k$ to the delimited continuation re-wrapped in the handler. Well-typed computations satisfy preservation, and progress: a closed well-typed computation with the empty effect row is either $\mathbf{return}\ v$ or takes a step.

## Depends on

- [Values](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/val.md)
- [Computations](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/comp.md)
- [Value types](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/vty.md)
- [Computation types](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/cty.md): the effect row is the finite set of operations that may escape a computation.
- [Typing of values](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/has-vty.md)
- [Typing of computations](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/has-cty.md)
- [Typing of operation clauses](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/has-clauses.md)
- [Small-step semantics](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/step.md)

## Proof depends on

- [Syntactic type soundness](../../type-systems-and-lambda-calculi/type-soundness/syntactic-type-soundness.md)
- [Single instantiation for computations](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/inst-5.md)
- [Double instantiation](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/inst-6.md)
- [Renaming preserves the typing of values](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/ren-5.md)
- [Renaming preserves the typing of computations](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/ren-6.md)
- [Evaluation contexts](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/ectx.md)
- [Operations handled by a context](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/handled.md)
- [Answers](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/answer.md)

## Sources

- G. Plotkin and M. Pretnar, "Handlers of algebraic effects", *ESOP 2009*, LNCS 5502, Springer, 2009
- A. Bauer and M. Pretnar, "An effect system for algebraic effects and handlers", *Logical Methods in Computer Science* 10(4), 2014
