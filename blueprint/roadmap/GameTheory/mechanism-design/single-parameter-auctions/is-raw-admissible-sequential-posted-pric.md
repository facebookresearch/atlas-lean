# A common price is admissible

Let `ν` be a probability law on `[0, ∞)`. For every order `σ`
and every common price `c`, the first-acceptor mechanism `sequentialPostedPrice σ (fun _ => c)`
with `n` bidders belongs to `IsRawAdmissible ν n`. The anonymous pricing benchmark uses `c ≥ 0`,
but the sign of `c` is not needed here.

* Its allocation is measurable and feasible.
* Its payments are jointly integrable, and its payment slice at every nonnegative report is
  integrable.
* For each bidder and `ν`-almost every true type, truth maximizes interim utility against every
  nonnegative alternative report, and truthful interim utility is nonnegative.

The incentive conditions come from `sequentialPostedPrice_isDSIC` and
`sequentialPostedPrice_isIndividuallyRational` by integration against the product law.
