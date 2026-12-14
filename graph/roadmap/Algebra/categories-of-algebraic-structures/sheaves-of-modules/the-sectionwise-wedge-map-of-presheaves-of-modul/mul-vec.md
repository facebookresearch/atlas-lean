# Mul Vec

Right multiplication by a vector, `⋀ⁿ M → M → ⋀ⁿ⁺¹ M`, `(x, m) ↦ x ∧ m`: Mathlib's wedge
product `exteriorPower.wedge R M n 1` with `m` read in `⋀¹ M`. The vector comes last, unlike in
`exteriorPower.wedgeLeft R M m n`, which gives `m ∧ x`.
