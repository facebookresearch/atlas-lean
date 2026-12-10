# Lemma 1 (commutativity of F-moves)

For a minimum decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and words `f₁ f₂ : Fin k → Fin σ` with
`f₁ ≠ f₂`, `leftCompanions f₁ ⊆ M` and `leftCompanions f₂ ⊆ M`, the F-move at `f₁` is valid in
`fMove f₂ M`, the F-move at `f₂` is valid in `fMove f₁ M`, and
`fMove f₁ (fMove f₂ M) = fMove f₂ (fMove f₁ M)`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Supplementary Material Section 2, Lemma 1 (the hypothesis `f₁ ≠ f₂` is derived: the source states the lemma for any two valid F-moves, and for `f₁ = f₂` the move need not stay valid).
