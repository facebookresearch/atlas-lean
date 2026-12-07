# Reads

The readability judgment `G ⊢read M` (the rules at the bottom of Figure 11 of the source),
defined inductively by four rules:

- `G ⊢read ∅`;
- `p q!{λᵢ; Gᵢ} ⊢read M` if `Gᵢ ⊢read M` for all `i ∈ I`;
- `p q?{λᵢ; Gᵢ} ⊢read M` if `M ≡ ⟨p, λₕ, q⟩ · M'` for some `h ∈ I` and `Gᵢ ⊢read M'` for all
  `i ∈ I`;
- `p q?{λᵢ; Gᵢ} ⊢read M` if no `⟨p, λᵢ, q⟩`, `i ∈ I`, is on top of `M` modulo `≡`, and
  `Gᵢ ⊢read M` for all `i ∈ I`.
