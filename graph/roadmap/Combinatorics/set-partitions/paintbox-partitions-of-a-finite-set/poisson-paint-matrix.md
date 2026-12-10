# The Poisson paintbox

For `A ≥ 0` and a measure `ν` on `ℝ`: the weighted paintbox
`weightPaintMatrix (Γ₀, …, Γ_{K-1})` averaged over a random number `K` of colours with the
Poisson law of mean `A` and colour weights `Γ₀, Γ₁, …` that are independent with law `ν` and
independent of `K`. The entry at `(P, Q)` is the integral of
`weightPaintMatrix (fun j : Fin K => Γ j) P Q` against the law `Po(A) ⊗ ν^ℕ` of
`(K, (Γ_j)_{j ∈ ℕ})` (`Measure.infinitePi`, the zero measure unless `ν` is a probability
measure).
