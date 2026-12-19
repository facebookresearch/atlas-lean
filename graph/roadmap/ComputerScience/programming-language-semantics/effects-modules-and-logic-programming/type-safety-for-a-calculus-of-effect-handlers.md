# Progress for a calculus of effect handlers

Fix a decidable equality on the operation names and a signature assigning each operation an argument type and a result type. Consider the [fine-grain call-by-value calculus](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/comp.md) with those operations, [deep handlers](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/val.md) $\{\mathbf{return}\ x \mapsto c_r;\ \mathrm{op}(x; k) \mapsto c_{\mathrm{op}}\}$ and [computation types](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/cty.md) $A \mathbin{!} \Delta$ annotated with the finite set $\Delta$ of operations that may escape the computation, with a [small-step semantics](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/step.md) in which an operation call is handled by the nearest enclosing handler for it, binding $k$ to the delimited continuation re-wrapped in the handler. Then a computation [typed](../../type-systems-and-lambda-calculi/effect-handling-lambda-calculus/has-cty.md) in the empty context under that signature with computation type $A \mathbin{!} \emptyset$ is either of the form $\mathbf{return}\ v$ for some value $v$, or has a one-step reduct.

## Sources

- G. Plotkin and M. Pretnar, "Handlers of algebraic effects", *ESOP 2009*, LNCS 5502, Springer, 2009
- A. Bauer and M. Pretnar, "An effect system for algebraic effects and handlers", *Logical Methods in Computer Science* 10(4), 2014
- M. Pretnar, "An Introduction to Algebraic Effects and Handlers", *ENTCS* 319 (MFPS XXXI), 2015, Theorem 4.2, at the empty effect set.
