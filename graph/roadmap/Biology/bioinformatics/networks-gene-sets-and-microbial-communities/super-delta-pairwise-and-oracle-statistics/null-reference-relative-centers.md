# Null Reference relative centers

Relative calibration for an independent null reference and a target of nonzero effect.
Let `Xⱼ, Yⱼ` be the target's two groups on a probability space with law `P`, and `Rⱼ, Sⱼ`
the reference groups on a separate probability space with law `Q` (joint law `P × Q`).
Within each of the four sequences observations are pairwise independent, with respective
Gaussian laws `N(μA,v), N(μB,v), N(μ₀,v), N(μ₀,v)`, where `μA ≠ μB` and `v > 0`.
No independence between groups of the same gene is needed. For group sizes `a(t), b(t) → ∞`,
form the pooled pair/oracle ratio `Lₜ = T(X−R,Y−S)/T(X,Y)` on those prefixes, zero when
the oracle is zero. For `P`-almost every fixed target, `Lₜ → 1/√2` `Q`-almost surely and
every choice of medians of its reference laws tends to `1/√2`. If `|Lₜ| ≤ H` `Q`-almost
surely for each `t` with a single `Q`-integrable `H`, then `E_Q[Lₜ] → 1/√2` as well.
