# Inflation, restriction and conjugation

Let `G` be a topological group and `A` a
topological representation of `G` over a commutative topological ring `k` (for example `G`
profinite and `A` a discrete `G`-module). The following are maps of continuous cohomology induced,
through Mathlib's `ContinuousCohomology.map`, by compatible pairs `(φ : G' → G, f : A → A')`,
`f(φ(σ') a) = σ' f(a)`, which act on cochains by `x ↦ f ∘ x ∘ φ`; for every `n ≥ 0`:

1. **Conjugation.** For a subgroup `H`, an `H`-submodule `B` of `A` (a Mathlib
   `Subrepresentation` of the restriction of `A` to `H`) and `σ ∈ G`, the pair
   `ˢH → H`, `τ ↦ σ⁻¹ τ σ`, and `B → σ B`, `b ↦ σ b`, where `ˢH = σ H σ⁻¹`, induces
   `σ_* : Hⁿ(H, B) → Hⁿ(ˢH, σ B)` (`ContinuousCohomology.conj`), an isomorphism with
   `1_* = id` and `(σ τ)_* = σ_* τ_*`. Here `ˢH` and `σ B` are any subgroup `K` and
   `K`-submodule `B'` with `x ∈ K ↔ σ⁻¹ x σ ∈ H` and `a ∈ B' ↔ σ⁻¹ a ∈ B`.
2. **Inflation.** For a normal subgroup `H`, the projection `G → G ⧸ H` and the inclusion
   `A^H → A` induce `inf : Hⁿ(G ⧸ H, A^H) → Hⁿ(G, A)` (`ContinuousCohomology.inflation`), with
   `A^H` the topological representation `TopRep.quotientToInvariants A H`.
3. **Restriction.** For a subgroup `H`, the inclusion `H → G` and the identity of `A` induce
   `res : Hⁿ(G, A) → Hⁿ(H, A)` (`ContinuousCohomology.restriction`).

Subgroups carry the subspace topology; they need not be closed.
