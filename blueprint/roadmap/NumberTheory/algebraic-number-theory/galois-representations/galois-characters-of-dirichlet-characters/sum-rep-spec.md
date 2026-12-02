# The representation of a sum of two characters

Let `ψ` and `ψ'` be Dirichlet characters mod
`N`, `N ≥ 1`, with values in a field `K`, `ι : K → E` a ring homomorphism to a topological field `E`
(for example the completion `K_λ` of a number field `K` at a finite place `λ` above `ℓ`), and `j :
ℤ_ℓ → E` a continuous ring homomorphism. Let `ψ̃ : Gal(ℚ̄/ℚ) → Kˣ` be `ψ` composed with the action
`σ ζ = ζ ^ a` of `Gal(ℚ̄/ℚ)` on the `N`-th roots of unity, `a ∈ (ℤ/N)ˣ`, and `χ_ℓ` the `ℓ`-adic
cyclotomic character. Then `ρ = ψ̃ ⊕ ψ̃' χ_ℓ^(k-1) : Gal(ℚ̄/ℚ) → GL₂(E)` (`sumRep`)

* is continuous for the Krull topology;
* is semisimple: its `E[Gal(ℚ̄/ℚ)]`-module is semisimple;
* for every prime `p ∤ N` with `p ≠ ℓ`, is trivial on every `σ` fixing the roots of unity of
  order prime to `p`; in particular `ρ` is unramified outside `Nℓ`, since the inertia groups at
  `p` fix those roots of unity
  (`ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn`);
* for every such `p` and every `σ` acting on the roots of unity of order prime to `p` in `ℚ̄` as
  `ζ ↦ ζ ^ p`, has trace `ι(ψ(p)) + ι(ψ'(p)) p^(k-1)` and determinant `ι(ψ(p) ψ'(p)) p^(k-1)`. An
  arithmetic Frobenius element at `p` acts as `x ↦ x ^ p` in a residue field above `p`; lifting
  that action to the roots of unity in `ℚ̄` is not part of this statement.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Remarque 6.2, p. 521, for the representation of an Eisenstein series as a direct sum of two representations of degree `1`.
