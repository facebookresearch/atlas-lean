# The Markov chain of a probabilistic counter machine

Finite control, counter, and
transition sets are enumerated by `Fin`; zero tests and ordinary transitions have disjoint
indices. Weights are positive computable integers, represented by constants, natural-number
polynomial coefficients, or a program certified to return a positive weight on every input.
Polynomial weights have a positive constant term and are evaluated directly at natural-number
counter values; their evaluations are positive natural numbers.

The chain on control/counter configurations uses `transitionProbability`: enabled transitions
fire in proportion to their weights, contributions to the same successor are added, and a
deadlock has a probability-one self-loop. The supplied initial configuration ensures the
state space is nonempty. Empty labels express the source's unlabeled chain.

`Decisive` uses the prerequisite path measure and zero-step-inclusive positive-transition
reachability; `decisive_iff_ae_eventually` gives its almost-sure eventual-resolution meaning.
`IsStatic` requires constant weights. `IsNatPolynomial` is the special case of the source's
polynomial weights given by polynomials with natural-number coefficients and a positive
constant term. The source (§3, after Definition 10) allows polynomials with nonnegative
coefficients and a positive constant term whose values are positive integers, a wider class
that includes `1 + n(n+1)/2`; that class is not encoded here.
`IsSafeOneCounter` requires every ordinary transition to have
`pre 0 = 1` and `post 0 ≤ 2`: it is enabled exactly when the counter is positive (at its source
control state) and changes it by −1, 0, or +1. `DecisivenessProblem` asks for decisiveness, and
`FiniteTargetInput` lists a finite target explicitly.

## Sources

- A. Finkel, S. Haddad, and L. Ye, "About decisiveness of dynamic probabilistic models", CONCUR 2023, LIPIcs 279, paper 14, doi:10.4230/LIPIcs.CONCUR.2023.14; arXiv:2305.19564v1, §§2–4, Definitions 6 and 11.
