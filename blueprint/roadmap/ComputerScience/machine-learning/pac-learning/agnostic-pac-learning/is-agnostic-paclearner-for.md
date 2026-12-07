# Fixed-sample agnostic PAC learner for a general loss

`IsAgnosticPACLearnerFor L m ε δ C 𝒟` asserts that some learner using `m`
samples is `(ε, δ)`-correct for the class `C` over the distribution family
`𝒟`: for every probability law `D ∈ 𝒟`, every class member `h ∈ C` has
integrable and almost-everywhere nonnegative loss, and so does the learner
output `A S` for every sample tuple `S : Fin m → Z`, including tuples of
product measure zero (so every risk below is a genuine expectation); nothing
is asserted for hypotheses never used. The product measure of the samples on
which the output risk exceeds the infimum class risk
`approximationError L D C` by more than `ε` is at most `δ`.

The accuracy and confidence parameters are `Set.Ioo (0 : ℝ≥0) 1` elements, as
in `IsPACLearnerFor`, so the endpoints `0` and `1` are excluded. No
measurability is required of the learner or of the failure event; the product
measure of that event is read as outer measure, as in CSLib. Risks are finite
real expectations under this predicate, with no extended infinite-risk
reading. A globally unbounded loss can still satisfy the predicate when the
used sections are integrable and almost-everywhere nonnegative under every
admitted law. The output is representation-independent (Remark 3.2): it need
not lie in `C`. On the empty class the benchmark is `sInf ∅ = 0`, so the
conclusion is that the outer measure of the failure event is at most `δ`,
equivalently the inner probability of success is at least `1 - δ`, not an
ordinary probability of a possibly nonmeasurable event. The CSLib error bound
becomes vacuous on the empty class while that predicate still asks for a
learner.
