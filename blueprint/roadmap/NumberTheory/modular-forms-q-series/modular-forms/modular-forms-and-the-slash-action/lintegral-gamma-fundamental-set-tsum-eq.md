# The unfolding of an integral against a series over `Γ∞ \ Γ`

Let `Γ ⊇ Γ∞` be a subgroup of
`SL(2, ℤ)` with fundamental set `D = gammaFundamentalSet Γ`, let `F : ℍ → [0, ∞]` be measurable and
`Γ`-invariant, and let `G : ℍ → [0, ∞]` be measurable with `G (z + 1) = G z`. Then

$$\int_D F(z) \sum_{r \in \Gamma_\infty \backslash \Gamma} G(r z)\, d\mu(z) =
\int_{\mathrm{strip}} F(z)\, G(z)\, d\mu(z).$$

The sum and the integral are exchanged by Tonelli's theorem, the change of variables `w = r z` moves
each term to `r • D`, and `ModularGroup.tiling_strip` assembles the translates into the strip. The
equality holds in `[0, ∞]`; no convergence is claimed. For `G (z) = Im(z)^σ` the sum is the coset
sum used for the Eisenstein series `E(z, σ)` of `Γ` at `∞` in its region of convergence; that
identification and the convergence are not proved here.
