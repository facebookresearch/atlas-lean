# Empirical (data-dependent) Rademacher generalization bound

**Empirical (data-dependent) Rademacher generalization bound** (Mohri, Rostamizadeh and
Talwalkar, Theorem 3.3(2); sharp form of Shalev-Shwartz and Ben-David, Theorem 26.5(2)): with
probability at least `1 - δ`, every `i : ι` satisfies
`𝔼_P[F i] ≤ (1/n) ∑ₖ F i (S k) + 2 R(F ∘ S) + 3 (b - a) √(log (2 / δ) / (2 n))`. It assumes a
probability measure, measurability of every `F i`, the interval bound, pointwise separability,
positive sample size and a positive confidence parameter.
