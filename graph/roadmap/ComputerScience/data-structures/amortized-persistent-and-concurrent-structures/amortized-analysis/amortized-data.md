# Amortized Data

An amortized structure with operation type `Op` and state type
`State`, in independent universes. Its data are `arity : Op → ℕ`,
`exec : Op → List State → State`, `inv : State → Prop`,
`cost : Op → List State → ℕ`, `Phi : State → ℝ`, and
`U : Op → List State → ℝ`. Its proof fields say that, whenever every
state in `ss` satisfies `inv` and `ss.length = arity f`, execution
preserves the invariant and
`(cost f ss : ℝ) + Phi (exec f ss) - (ss.map Phi).sum ≤ U f ss`;
they also say that `Phi` is nonnegative on invariant states.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, locale `Amortized`.)
