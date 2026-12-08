# Population Rademacher generalization bound

**Population Rademacher generalization bound** (Mohri, Rostamizadeh and Talwalkar,
Theorem 3.3(1); sharp form of Shalev-Shwartz and Ben-David, Theorem 26.5(1)): with probability at
least `1 - δ`, every `i : ι` satisfies
`𝔼_P[F i] ≤ (1/n) ∑ₖ F i (S k) + 2 R_n(F) + (b - a) √(log (1 / δ) / (2 n))`. It assumes a
probability measure, measurability of every `F i`, the interval bound, pointwise separability,
positive sample size and a positive confidence parameter.
