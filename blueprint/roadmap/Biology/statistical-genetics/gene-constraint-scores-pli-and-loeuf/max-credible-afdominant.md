# Maximum credible population allele frequency, dominant model

`q_max = π · A / (2 · φ)` for a disorder of prevalence `π`, a maximum allelic contribution `A`
(the largest fraction of the cases attributable to one variant) and a penetrance `φ`: the largest
frequency `π · A` of the cases attributable to one variant, divided by the `2` chromosomes of an
individual and by the penetrance. This is the formula of Whiffin et al. (2017, Results, "Defining
maximum credible population AF": `1/500 × 1/2 × 0.02 × 1/0.5 = 4.0 × 10⁻⁵`, and the legend of
Table 1); the formula displayed in their Materials and Methods and Supplementary Methods omits the
factor `1/2`. Under the dominant model's assumptions and Hardy–Weinberg proportions, the frequency
`q` of the variant satisfies `q ≤ q_max` only to first order in `q`: `maxCredibleAF_spec` proves
that the carrier frequency `carrierProb q = 1 - (1 - q)²` is at most `2 · q_max` and that
`q ≤ q_max + 2 · q_max²`. The value is `0` when `φ = 0`, as Lean's division is total.
