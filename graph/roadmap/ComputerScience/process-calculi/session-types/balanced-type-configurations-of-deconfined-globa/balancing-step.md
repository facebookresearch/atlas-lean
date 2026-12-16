# Balancing Step

One unfolding of the balancing rules (Figure 11 of the source; Figure 9 without the
readability side conditions): `BalancingStep checksReads R G M` holds if `G ∥ M` is the
conclusion of a rule whose premises `G' ∥ M'` lie in `R` and, when `checksReads` holds, whose
readability side conditions hold.

- `⊢ End ∥ ∅`;
- `⊢ p q!{λᵢ; Gᵢ} ∥ M` if `⊢ Gᵢ ∥ M · ⟨p, λᵢ, q⟩` and `Gᵢ ⊢read M` for all `i ∈ I`;
- `⊢ p q?{λᵢ; Gᵢ} ∥ M` with `M ≡ ⟨p, λₕ, q⟩ · M'`, `h ∈ I`, if `⊢ Gₕ ∥ M'` and `Gᵢ ⊢read M'`
  for all `i ∈ I`.
