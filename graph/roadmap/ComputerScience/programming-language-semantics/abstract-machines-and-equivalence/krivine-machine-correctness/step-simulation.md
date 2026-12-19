# Weak head simulation of a Krivine step

Suppose the Krivine machine takes one [Step](../step.md) from a state $s$ to a state $s'$. For a state $(t,e,\pi)$, write $D(t,e,\pi)$ for the value of the closure $(t,e)$ applied to the values on the finite stack $\pi$, top first, with no arguments for an empty stack (see [Decode](../decode-3.md)).

Then $D(s)=D(s')$ or $D(s)$ reduces to $D(s')$ by one grouped weak head contraction. Such a [Head Step](../head-step.md) consumes a positive-arity head block with its full prefix of closed arguments and keeps any further arguments in order.

The individual rules are covered separately:

- [Pushing a Krivine argument preserves the decoded term](application.md)
- [A successful Krivine lookup preserves the decoded term](variable.md)
- [A Krivine abstraction step contracts one head block](abstraction.md)

## Sources

- J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf), author copy dated 4 October 2006, §2, pp. 6–8, weak head reduction, execution and Theorem 3. The zero-or-one alternative follows the cases in the proof on p. 8. The result for raw terms that allow adjacent abstraction blocks is proved here.
- Published version: *Higher-Order and Symbolic Computation* 20(3) (2007), [199–207](https://doi.org/10.1007/s10990-007-9018-9) (not read; unverified).
