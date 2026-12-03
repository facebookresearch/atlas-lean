# With one read per site every `α` has the same sequence-only likelihood

If no site is
covered by more than one read, then `L(α) = ∏ᵢ ∑_g P(g) P(bᵢ | g)` with
`P(b | g) = ∑ₑ P(b | g, e) P(e)`, whatever `α`.
