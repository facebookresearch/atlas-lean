# Sites of type at least `i` at time `t`

For a distance `ρ`, a speed `α` and sets `M j` of
space–time points (the opportunities for the `(j + 1)`-th mutation), `covered ρ α M i t` is
defined by recursion on `i`:

* `covered ρ α M 0 t` is the whole space;
* `x ∈ covered ρ α M (i + 1) t` iff some `(y, s) ∈ M i` with `0 ≤ s ≤ t` and
  `y ∈ covered ρ α M i s` satisfies `ρ y x ≤ α (t - s)`.

## Sources

- J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*, arXiv:2001.01175 (2020), Section 4 (the sets `ψ_k(t)` and `R(x, t)` of Equation (8), with `M i` in the role of `Π_{i+1}`).
