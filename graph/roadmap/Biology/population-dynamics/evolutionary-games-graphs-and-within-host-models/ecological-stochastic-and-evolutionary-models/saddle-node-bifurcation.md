# Saddle-node bifurcation driven by fear

In the dual-fear SIP model, vary one fear level,
`k₁` (`κ k = (k, k₂)`) or `k₂` (`κ k = (k₁, k)`), the other parameters being fixed. Let `E` be an
equilibrium with positive densities at a critical fear level `k* > 0`, where the Jacobian matrix
`J = J(E)` has `det J = 0` and `tr J < 0`, the eigenvalue `0` is simple (the coefficient `Ψ₂` of
`λ` in the characteristic polynomial of `J` is nonzero), and, for nonzero vectors `v, w` with
`J v = 0` and `wᵀ J = 0`, Sotomayor's conditions `w · ∂ₖF(E, k*) ≠ 0` and `w · D²F(E)(v, v) ≠ 0`
hold, `F` being the vector field. Then there are a neighbourhood `U` of `E`, `ε > 0` and a side
`σ = ±1` such that for every fear level `k` with `0 < σ (k - k*) < ε` the field has no zero in
`U`, for every `k` with `0 < σ (k* - k) < ε` it has exactly two zeros in `U`, and these zeros tend
to `E` as `k` tends to `k*`: for every neighbourhood `V` of `E` there is `η > 0` such that for
every `k` with `0 < σ (k* - k) < η` every zero of the field in `U` lies in `V`. So two equilibria
collide at `E` and disappear as `k` crosses `k*`.

The source's version: a saddle-node bifurcation occurs near the coexistence equilibrium `E₄` as
`k₁` or `k₂` crosses a critical value at which `det J(E₄) = 0` and `tr J(E₄) < 0`. Its proof
invokes Sotomayor's theorem: for `k₁` it computes `w · ∂ₖF` and asserts that it is nonzero, it
asserts the second-derivative condition without computing it, and it does not require the zero
eigenvalue to be simple.

## Sources

- K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, "Dual fear phenomenon in an eco-epidemiological model with prey aggregation", Eur. Phys. J. Plus 139 (2024) 518, arXiv:2308.06772v1, Theorems 5.1 and 5.2; the zero eigenvalue and the two nondegeneracy conditions are those of the proof of Theorem 5.1, and the simplicity of the zero eigenvalue is a hypothesis of Sotomayor's theorem (L. Perko, *Differential Equations and Dynamical Systems*, 2nd ed., Springer (1996), Chapter 4, Theorem 1 (Sotomayor), p. 330).
