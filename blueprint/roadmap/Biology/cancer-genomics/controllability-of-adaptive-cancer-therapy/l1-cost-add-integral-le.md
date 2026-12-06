# Subgradient inequality for the sparsity term

Let `u` and `w` be controls whose
components are integrable on `Q`, and let `lam` be a subgradient of the sparsity term at `u`
(`IsL1Subgradient`). Then `g(u) + ∬_Q ∑ᵢ lam i (w i - u i) ≤ g(w)`, where `g = l1Cost S`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3.2, (3.25).
