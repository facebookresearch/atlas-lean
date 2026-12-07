# Deterministic Moran version of Eigen's finite quasispecies model

Let `κ ≥ 2`,
`0 < q < 1`, let `f` be positive fitnesses on the classes `{0, …, ℓ}` with class mutation matrix
`M`, and let `x*` have nonnegative entries summing to one with Eigen's vector field zero at `x*`.
Then a vector `y` with nonnegative entries summing to one is a fixed point of the map
`y ↦ (∑ᵢ yᵢ f(i) M(i, k) / ∑ᵢ yᵢ f(i))ₖ` iff Eigen's vector field is zero at `y`; and every
sequence with `xₖ(n + 1) = ∑ᵢ xᵢ(n) f(i) M(i, k) / ∑ᵢ xᵢ(n) f(i)` for all `n` and `k`, whose
initial value has nonnegative entries summing to one, converges to `x*`.

Dalmau (2017), Section 2, states this under Assumption (A1), `f(0) > f(k)` for `k ≥ 1`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2: the model (DM) and the remark after Proposition 2.1 that its fixed point is the same `x*` and attracts its orbits.
