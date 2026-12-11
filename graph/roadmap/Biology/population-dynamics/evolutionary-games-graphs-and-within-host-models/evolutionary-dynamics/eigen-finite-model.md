# Eigen's finite quasispecies model

Let `κ ≥ 2`, `0 < q < 1` and let `f` be positive
fitnesses on the classes `{0, …, ℓ}`; let `M` be the class mutation matrix and `W = diag(f) M`,
so `W(i, k) = f(i) M(i, k)`. Then every entry of `W` is positive, and there is a vector `x*`
such that:
* `x*` has nonnegative entries summing to one and is a zero of Eigen's vector field
  `x ↦ (∑ᵢ xᵢ f(i) M(i, k) - xₖ ∑ᵢ xᵢ f(i))ₖ`, and it is the only such vector;
* `x*` has positive entries and is a left eigenvector of `W` for the mean fitness
  `φ* = ∑ᵢ x*ᵢ f(i)`, and `φ*` is the Perron root of `W`: a complex eigenvalue of `W` with
  `|μ| ≤ φ*` for every complex eigenvalue `μ` of `W`;
* every `x : ℝ → ℝ^{ℓ+1}` with `x'(t)` equal to Eigen's vector field at `x(t)` for every
  `t ≥ 0`, whose initial value has nonnegative entries summing to one, satisfies `x(t) → x*` as
  `t → ∞`.

Dalmau (2017), Proposition 2.1 and the remark after it, states this under Assumption (A1),
`f(0) > f(k)` for `k ≥ 1`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2, Proposition 2.1 and the remark after it.
