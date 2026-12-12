# The benchmark class

A single-item mechanism for bidders `Fin m` whose values are
i.i.d. with law `ν` and whose legal reports are `[a, b]`: an allocation rule `p` (bidder `i`
gets the item with probability `p t i`) and a payment rule `x` (bidder `i` pays `x t i` to the
seller), on every report profile `t`. It is admissible when

* the allocation is measurable, each probability lies in `[0, 1]` and they sum to at most `1`
  at every profile (so withholding is feasible);
* payments are integrable under the product law `ν^m`, and so is every own-report slice
  `t ↦ x (update t i s) i` at a legal report `s ∈ [a, b]`;
* truthful reporting is Bayesian incentive compatible on `[a, b]` against truthful others
  (the interim rules of `SingleParameter`, Myerson 1981, (4.1) and (3.5));
* every legal type gets nonnegative interim utility (interim individual rationality).

Mechanisms whose own-report curves are almost surely incentive compatible and individually
rational belong to this class when they also meet the feasibility, measurability and
integrability conditions (`isAdmissible_of_ae`).
