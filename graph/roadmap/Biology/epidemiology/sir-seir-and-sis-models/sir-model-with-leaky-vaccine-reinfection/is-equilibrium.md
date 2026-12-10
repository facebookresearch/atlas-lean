# Is Equilibrium

A stationary solution of the source's PDE system (5), in the weak sense of its eq. (10), with
age profiles `I` and `S` on `[0, ∞)` and force of infection `Λ = forceOfInfection I`:

* `I(a) = I(0) P(T_I > a)` and `S(a) = S(0) P(T_V > a) exp(-Λ ∫₀^a E_u[σ(u)] du)` for `a ≥ 0`,
  the source's profiles `I(0) exp(-∫₀^a μ_I)` and
  `S(0) exp(-∫₀^a μ_V - Λ ∫₀^a E_u[σ(u)] du)` with the survival functions in place of
  `exp(-∫₀^a μ_I)` and `exp(-∫₀^a μ_V)`, as in the source's proof of its Proposition 3;
* the boundary conditions `I(0) = Λ ∫₀^∞ E_a[σ(a)] S(a) da` and
  `S(0) = ∫₀^∞ μ_I I + ∫₀^∞ μ_V S`;
* `I(0) ≥ 0`, `S(0) ≥ 0`, both profiles are integrable on `(0, ∞)` and
  `∫₀^∞ I + ∫₀^∞ S = 1`.

## Sources

- F. Foutel-Rodier, A. Charpentier and H. Guérin, *Optimal vaccination policy to prevent endemicity: a stochastic model*, J. Math. Biol. 90 (2025), 10, doi:10.1007/s00285-024-02171-z; preprint arXiv:2306.13633v3, Section 3.1, eqs. (5), (13) and (14).
