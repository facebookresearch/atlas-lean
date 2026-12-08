# Game-theoretic witnessing theorem

Let `T` be a universal theory over a vocabulary `L`:
every sentence of `T` is a universal closure of a quantifier-free formula. Let `le` be a
bounding predicate, any quantifier-free formula in two free variables (it need not be an
order), with a constant `0` such that `T ⊢ ∀ z, le(0, z)`. Let `T` be closed under
if-then-else, and let
`φ(x) = ∃ y₁ ≤ t₁(x) ∀ x₁ ≤ s₁(x, y₁) ⋯ ∃ yₖ ≤ tₖ ∀ xₖ ≤ sₖ ϕ(x, x⃗, y⃗)`,
with each `≤` read as `le` and `ϕ` quantifier-free. Then `T ⊢ ∀ x, φ(x)` if and only if the
truthifier has a universal winning `L`-strategy (of some finite length `ℓ`, i.e. `O(1)`) in
the tree exploration game of `φ(x)`.

This generalizes the source's statement, where `le` is the order `≤` of a bounded theory. The
source does not define "bounded theory" formally. The premise `T ⊢ ∀ z, le(0, z)` is the
property of `0` that its proof uses: in the reduction of the bounded tree exploration game to
the unbounded one (Appendix B.1), `0` is the move a player makes in place of an invalid one,
so `0` must be a valid move for both players on every board. In the source's application
`L` is `ℒ_UT^i`, which contains the constant `0` and a function symbol `≤` for the
characteristic function of the order; `≤` is the quantifier-free formula `≤(a, b) = 1`; `T` is
`UT_PV^i`, the theory of all universal `ℒ_UT^i`-sentences true in `ℕ`, which contains the sentence
`∀ z, ≤(0, z) = 1` and is universal and closed under if-then-else (the source's
theorem on the main properties of `UT_PV^i`).
Boards range over models of `T` in the universe of the completeness theorem for arbitrary
languages.

## Sources

- J. Li and I. C. Oliveira, "Unprovability of Strong Complexity Lower Bounds in Bounded Arithmetic", STOC 2023, DOI 10.1145/3564246.3585144, arXiv:2305.15235v1, Theorem 1.6 (restated as Theorem 3.1; proved via Herbrand's theorem in Appendix B.1).
