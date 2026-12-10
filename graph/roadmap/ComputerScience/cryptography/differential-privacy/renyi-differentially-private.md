# Rényi differential privacy

A mechanism `M : X → Measure Ω` is `(α, ε)`-Rényi
differentially private for the neighbouring relation `Adj` if `0 ≤ ε`, `1 < α`, and
`renyiDiv (M x) (M y) α ≤ ε` for all `x, y` with `Adj x y`, where `renyiDiv` is the Rényi
divergence of order `α` between measures, with the natural logarithm (Mironov, *Rényi
Differential Privacy*, IEEE CSF 2017, arXiv:1702.07476v3, Definition 4, at the orders `α > 1` of
Definition 3). Definition 4 states no condition on `ε`; as in `IsRDP`, `0 ≤ ε` is required here,
which matters only when no two databases are neighbours or `M` does not take probability measures,
since otherwise it follows from `renyiDiv_nonneg`. As for `DifferentiallyPrivate`, `M` may take
any measures, but the divergence is meant for probability measures; for others the bound can hold
trivially, since `renyiDiv 0 ν α = ⊥` for `1 < α`.
