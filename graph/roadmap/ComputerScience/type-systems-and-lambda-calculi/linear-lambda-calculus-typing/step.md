# Call-by-value reduction of the linear λ-calculus

**Call-by-value reduction of the linear λ-calculus**, one step, left to right. A β-redex
`(λx. t) v` steps to `t[v/x]` when the abstraction `λx. t` is locally closed and `v` is a value; a
tensor elimination of a pair of values substitutes both components; a unit elimination of the
unit continues with its body; a projection of an additive pair selects a component without
evaluating it; a sum elimination of an injected value substitutes it into the matching branch.
Otherwise an existing step of the selected operand lifts to the whole term, the operand being the
leftmost one that is not a value among: the function of an application and then its argument, the
components of a tensor pair, the payload of an injection, and the discriminants of the
eliminations. Nothing steps under a binder or inside an additive pair.
