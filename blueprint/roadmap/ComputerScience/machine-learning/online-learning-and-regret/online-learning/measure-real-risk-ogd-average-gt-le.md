# Measure Real risk ogd average gt le

Projected-gradient high-probability form: with `μ`-measure at least `1 - δ`, the risk of
the averaged projected-gradient iterates is at most the comparator risk plus `G * D / √T`
plus the deviation term `(b - a) * √(8 * log (1 / δ) / T)`. The regret hypothesis is
discharged by `ogd_regret` at step size `D / (G * √T)` with positive gradient and distance
bounds.
The decision space is a second-countable real inner-product space with its Borel σ-algebra.
The examples are measurable, independent, and share the common law; the jointly measurable
loss is convex in the decision on the convex set; the horizon is positive; the comparison
is with one fixed comparator in the set, which need not be best in class. The probability
form assumes a loss range on the set and a positive tolerance. The start point lies in the
set at distance at most `D` from the comparator; the update map is nonexpansive, takes values
in the set, and fixes the comparator; the measurable update direction satisfies the supporting
inequality toward the comparator and the norm bound on the set. No diameter bound on the set
is needed.
