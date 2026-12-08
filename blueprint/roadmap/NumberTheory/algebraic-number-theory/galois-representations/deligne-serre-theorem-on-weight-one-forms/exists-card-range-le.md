# Uniform bound on the images of the representations modulo `ℓ`

**Uniform bound on the images of the representations modulo `ℓ`** (Lemmes 8.3–8.4 of
Deligne–Serre). Let `N ≥ 1`, let `a_p, e_p` be elements of a commutative ring `R` (the eigenvalues
of a weight-one cuspidal eigenform and the values `ε(p)` of its character, in the ring of integers
of a number field `K`), with finitely many values `e_p`. Let `L` be a set of primes and, for each
`ℓ ∈ L`, `r_ℓ : R → 𝔽_ℓ` a ring map (reduction modulo a place `λ_ℓ` of `K` above `ℓ` of degree
`1`) and `ρ_ℓ : Gal(ℚ̄/ℚ) → GL₂(𝔽_ℓ)` a semisimple representation with open kernel such that
`det(1 - ρ_ℓ(σ)T) = r_ℓ(1 - a_p T + e_p T²)` for every arithmetic Frobenius element `σ` at a prime
`p ∤ Nℓ`. Assume:
* the Chebotarev density theorem, in the form `ChebotarevDensity`;
* the finiteness of the eigenvalues outside sparse sets (Deligne–Serre, Proposition 5.5,
  pp. 519–520, deduced there from Rankin's bound (5.1.1), p. 518): for every `η > 0` there are a
  set `X_η` of primes of upper density at most `η` and a finite set containing `a_p` for every
  prime `p ∤ N`, `p ∉ X_η`.

Then there is a constant `A` with `|G_ℓ| ≤ A` for every `ℓ ∈ L`, where `G_ℓ = ρ_ℓ(Gal(ℚ̄/ℚ))`.

Lemme 8.3 (`satisfiesFewCharpolys_of_chebotarev`): by Chebotarev, all but a proportion `η` of
`G_ℓ` has `det(1 - gT)` among the reductions of the finitely many `1 - a_p T + e_p T²`, `p ∉ X_η`,
so `G_ℓ` satisfies the condition `C(η, M)`. Lemme 8.4: `G_ℓ` is a semisimple subgroup
(`semisimple_range`), and Proposition 7.2
(`Matrix.GeneralLinearGroup.exists_card_le_of_satisfiesFewCharpolys`) with `η = 1/4` bounds it.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Lemmes 8.3 and 8.4, p. 525.
