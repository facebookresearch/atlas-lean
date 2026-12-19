# Krivine machine correctness

Krivine's machine uses call-by-name reduction at the head of a term, never under an abstraction. Compilation groups each run of consecutive abstractions into a single block $\lambda_n$ of positive arity $n$. In the grouped de Bruijn syntax ([Term](../term.md)), a variable $\langle\nu,i\rangle$ skips $\nu$ blocks and selects slot $i$ of the next block. Both indices are nonnegative integers. Here slots start at zero rather than one. The results also cover raw terms with adjacent blocks, which stay separate.

A [Closure](../closure.md) pairs a term with an environment. An environment ([Env](../env.md)) is empty or consists of a parent environment and a finite list of closures, possibly empty. A [State](../state.md) adds a finite stack of argument closures to the current closure. The [Step](../step.md) rules stop at a constant, at a block with too few arguments or on a failed lookup, whether a frame or its requested slot is missing.

- [The value of a Krivine closure is closed](closure-value.md)
- [Pushing a Krivine argument preserves the decoded term](application.md)
- [A successful Krivine lookup preserves the decoded term](variable.md)
- [A Krivine abstraction step contracts one head block](abstraction.md)
- [Weak head simulation of a Krivine step](step-simulation.md)

## Sources

- J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf), author copy dated 4 October 2006, §2, pp. 5–8, compilation, weak head reduction, machine states, closure values and Theorem 3. The slot numbering and the allowance for adjacent blocks are conventions of the linked definitions.
- Published version: *Higher-Order and Symbolic Computation* 20(3) (2007), [199–207](https://doi.org/10.1007/s10990-007-9018-9) (not read; unverified).
