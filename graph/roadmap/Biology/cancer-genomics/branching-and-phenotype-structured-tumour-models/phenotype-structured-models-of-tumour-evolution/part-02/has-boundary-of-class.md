# Domain with `Cᵏ` boundary

An open set `Ω ⊆ ℝᵈ` has `Cᵏ` boundary when every boundary
point `x` has a ball `B(x, r)`, `r > 0`, a unit vector `ν` and a function `g : ℝᵈ → ℝ` that is
`Cᵏ` on `B(x, r)` and constant along `ν` (`g (y + s ν) = g y`), such that
`Ω ∩ B(x, r) = {y ∈ B(x, r) : ⟪y, ν⟫ < g y}`: near `x`, `Ω` is the side `⟪y, ν⟫ < g y` of the
graph of a `Cᵏ` function over the hyperplane `ν^⊥`.

## Sources

- L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.1, where the coordinates are reoriented so that the graph is over the first `d - 1` axes (`Ω` lies on the side `x_d > γ(x₁, …, x_{d-1})`, that is, `ν = -e_d` and `g = -γ` here); H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorems 2.1 and 2.2 (`C³`-boundary).
