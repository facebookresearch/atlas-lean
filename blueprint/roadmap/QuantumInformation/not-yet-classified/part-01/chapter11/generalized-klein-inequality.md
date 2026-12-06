# Generalized Klein's inequality

**Generalized Klein's inequality** (Nielsen–Chuang, Problem 11.1). Let `A` and `B` be
self-adjoint operators on a finite-dimensional complex inner product space `E`, let `f : ℝ → ℝ`
be convex on a convex set `S ⊆ ℝ` that contains the spectra of `A` and `B`, and let
`f' : ℝ → ℝ` be such that `f` has derivative `f' b` at each point `b` of the spectrum of `B`.
Then

`re tr((cfc f' B) ∘ (A - B)) ≤ re tr(cfc f A) - re tr(cfc f B)`,

i.e. `tr(f(A) - f(B)) ≥ tr((A - B) f'(B))`, where `cfc f A` is `f(A)`, the function `f` applied
to `A` by the continuous functional calculus, and `tr` is the trace of linear maps of `E`.

Nielsen and Chuang pose the problem for a convex function `f` from the real numbers to the real
numbers, which induces a function on Hermitian operators as described in their Section 2.1.8.

## Sources

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge University Press, 2000, Problem 11.1, p. 525; formalized by Axiomatic AI as `generalized_klein_inequality` in `AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167).
