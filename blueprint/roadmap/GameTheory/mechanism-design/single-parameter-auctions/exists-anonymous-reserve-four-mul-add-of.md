# A common reserve within `ε` of the factor-four bound

Fix a mechanism of the class and
`ε > 0`. Then some reserve `ρ ≥ 0` satisfies
`∫ ∑ x ≤ 4 · eagerReserveRevenue (Measure.pi ν) (fun _ => ρ) + ε`. The reserve may depend on the
mechanism and on `ε`; the statement is one-sided, and no best reserve is claimed to exist (the
supremum over reserves need not be attained, for instance for unbounded regular laws).

The bidders are independent. Each marginal is a probability law on `[0, ∞)` whose revenue curve
is concave on `(0, 1]`. The class: measurable allocations in `[0, 1]` summing to at most one at each
profile; payments `x` jointly Bochner integrable, of either sign; interim incentive compatibility
for all types and reports in `[0, ∞)`; interim individual rationality at type `0`. The interim
rules are Bochner integrals of report slices, `0` by convention at a report whose payment slice is
not integrable; the `…_of_slices` version assumes every slice at every report `s ≥ 0` integrable.
