# Integral risk ogd average le

Projected-gradient corollary in expectation: the expected risk of the average of the
projected-gradient iterates at step size `D / (G * √T)` is at most the comparator risk
`risk ℓ ν u` plus `G * D / √T`. The regret hypothesis is discharged by `ogd_regret` with
positive gradient and distance bounds.
The decision space is a second-countable real inner-product space with its Borel σ-algebra.
The examples are measurable, independent, and share the common law; the jointly measurable loss
is convex in the decision on the convex set; the horizon is positive; the comparison is with
one fixed comparator in the set, which need not be best in class. The expectation form
assumes a uniform absolute loss bound on the set. The start point lies in the set at distance
at most `D` from the comparator; the update map is nonexpansive, takes values in the set, and
fixes the comparator; the measurable update direction satisfies the supporting inequality
toward the comparator and the norm bound on the set. No diameter bound on the set is needed.
