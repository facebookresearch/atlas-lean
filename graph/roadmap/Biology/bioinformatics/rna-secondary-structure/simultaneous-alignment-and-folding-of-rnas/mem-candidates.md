# Membership in the candidate set

A pair `a` is a candidate for `θ₁` if and only if its
ends are positions of `s` with `a.1 < a.2` and `θ₁ ≤ Pr[a | A]`:
`a ∈ E.candidates θ₁ ↔ a.1 < s.length ∧ a.2 < s.length ∧ a.1 < a.2 ∧ θ₁ ≤ E.pairProb a`.
