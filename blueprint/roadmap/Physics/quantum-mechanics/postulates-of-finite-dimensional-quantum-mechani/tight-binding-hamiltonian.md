# Tight-binding chain Hamiltonian with a single impurity site

**Tight-binding chain Hamiltonian with a single impurity site** (Feynman, Leighton and Sands,
*The Feynman Lectures on Physics*, Vol. III, Sections 13-1, 13-2 and 13-6, Eq. (13.28)).

For real site energy `E₀`, hopping amplitude `A` (in the physical model `A > 0`), and impurity
energy shift `F` at site `0`, `tightBindingHamiltonian E₀ A F` is the `ℂ`-linear map
`H_F : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ)` given on every amplitude sequence `a : ℤ → ℂ` and site `n : ℤ` by

`(H_F a) n = (E₀ + F * δ n 0) * a n - A * (a (n + 1) + a (n - 1))`,

where `δ n 0` is `1` for `n = 0` and `0` otherwise. A *formal solution of energy* `E : ℝ` is a
sequence `a : ℤ → ℂ` satisfying `H_F a = (E : ℂ) • a`, and an *eigenvector* is a nonzero formal
solution lying in `ℓ²(ℤ)` (`lp (fun _ : ℤ => ℂ) 2`). With lattice spacing `b > 0`, site `n` sits
at `x_n = n * b`.
