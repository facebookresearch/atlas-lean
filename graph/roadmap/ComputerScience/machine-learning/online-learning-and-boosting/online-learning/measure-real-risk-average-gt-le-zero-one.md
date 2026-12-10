# Measure Real risk average gt le zero one

Primary-source form for `[0, 1]` losses: with `μ`-measure at least `1 - δ`, the risk of the
average iterate is at most the comparator risk plus `R / T` plus
`√(8 * log (2 / δ) / T)`, recovering Hazan, *Introduction to Online Convex Optimization*,
second edition, Section 9.2.
The decision space is a second-countable real normed space with its Borel σ-algebra.
The examples are measurable, independent, and share the common law; the jointly measurable
loss is convex in the decision on the convex set; the horizon is positive; the comparison
is with one fixed comparator in the set, which need not be best in class. The probability
form assumes the `[0, 1]` loss range on the set and a positive tolerance. The
iterates stay in the set, are measurable with respect to the strict past, and have cumulative
regret at most `R` against the comparator on every path.
