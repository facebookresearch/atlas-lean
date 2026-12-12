# Solutions of the infinite quasispecies system

For fitnesses `f : ℕ → ℝ` and a real `a`,
a map `y` from `ℝ` to the space `ℓ¹` of absolutely summable real sequences solves the infinite
class system when, at every time `t ≥ 0`, it is differentiable in the `ℓ¹` norm with derivative
the sequence
`(∑_{i=0}^{k} yᵢ(t) f(i) e^{-a} a^{k-i} / (k-i)! - yₖ(t) ∑_{i ≥ 0} yᵢ(t) f(i))ₖ`, the series
`∑_{i ≥ 0} yᵢ(t) f(i)` read as `0` when it does not converge absolutely.

Dalmau (2017), Section 2, takes the maximal solution in `ℓ¹` of the Cauchy problem for (Eig∞),
on an open time interval containing `0`, for `a > 0` and fitnesses satisfying Assumption (B).

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2, the paragraph on solutions in `ℓ¹`.
