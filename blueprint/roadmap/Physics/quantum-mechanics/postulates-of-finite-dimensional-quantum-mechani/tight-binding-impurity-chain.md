# Tight-binding chain with a single impurity site: bounded self-adjointness and free dispersion

**Tight-binding chain with a single impurity site: bounded self-adjointness and free
dispersion** (Feynman, Leighton and Sands, *The Feynman Lectures on Physics*, Vol. III,
Sections 13-1, 13-2 and 13-6, Eq. (13.28)).

For real site energy `E₀` and hopping amplitude `A > 0`, writing
`H F := tightBindingHamiltonian E₀ A F`:

1. for every real impurity shift `F`, `H F` restricts to a bounded self-adjoint operator
   `T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2` such that `⇑(T a) = H F ⇑a` for all
   `a ∈ ℓ²(ℤ)`, `IsSelfAdjoint T`, and `‖T - (E₀ : ℂ) • ContinuousLinearMap.id ℂ _‖ ≤ 2 * A + |F|`;
2. for `F = 0`, every lattice spacing `b > 0`, and every wave number `k : ℝ`, the plane wave
   `n ↦ exp (↑(k * n * b) * Complex.I)` is a formal solution of `H 0` with energy
   `E₀ - 2 * A * Real.cos (k * b)`;
3. for every `b > 0`, the dispersion energies `k ↦ E₀ - 2 * A * Real.cos (k * b)` have range
   exactly the closed band `Icc (E₀ - 2 * A) (E₀ + 2 * A)`.
