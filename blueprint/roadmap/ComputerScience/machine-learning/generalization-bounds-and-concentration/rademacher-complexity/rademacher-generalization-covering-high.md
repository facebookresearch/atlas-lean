# Single-scale covering generalization bound

Combining
`rademacherComplexity_sampleValues_le_of_le`
with `rademacher_generalization_population_highProb`, if `|F i z| ≤ B` and the empirical covering
number at scale `α` is uniformly bounded by `N`, then with probability at least `1 - δ`, every
`i : ι` satisfies
`𝔼_P[F i] ≤ (1/n) ∑ₖ F i (S k) + 2 (α + B √(2 log N / n)) + 2 B √(log (1 / δ) / (2 n))`. It
assumes a probability measure, measurability of every `F i`, the absolute bound `|F i z| ≤ B`,
pointwise separability, positive sample size, the uniform covering bound and a positive confidence
parameter.
