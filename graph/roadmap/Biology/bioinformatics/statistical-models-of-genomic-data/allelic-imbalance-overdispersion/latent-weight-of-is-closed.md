# Latent weight of a closed model class

Let `Ω` be finite and `𝒬` a nonempty set of
probability distributions on `Ω`, closed in the topology of `StdSimplex ℝ Ω` (induced by the
embedding in `Ω → ℝ`: the topology of pointwise convergence of the weights, which is also that of
the total variation distance). For every distribution `P` on `Ω`:
* `λ_𝒬(P) = 1` if and only if `P ∈ 𝒬`;
* `λ_𝒬(P) = max_{Q ∈ 𝒬} min_{ω : Q ω > 0} P ω / Q ω`, the maximum attained by some `Q ∈ 𝒬`; the
  inner minimum runs over the support of `Q`, which is nonempty;
* equivalently, reading `P ω / Q ω` as `+∞` (`⊤` in `EReal`) for every `ω` with `Q ω = 0`, also
  when `P ω = 0`, `λ_𝒬(P) = max_{Q ∈ 𝒬} min_{ω ∈ Ω} P ω / Q ω` in `EReal`, attained by some
  `Q ∈ 𝒬`.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Theorem 2.2 (the first item), Theorem 2.3 (the third item, with the attainment) and equation (2.3)
in its proof (the inner minimum over the support).
