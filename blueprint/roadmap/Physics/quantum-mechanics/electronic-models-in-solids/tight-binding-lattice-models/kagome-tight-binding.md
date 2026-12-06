# Kagome nearest-neighbour tight-binding model

Let `a₁, a₂ ∈ ℝ²` have equal length
`2ℓ > 0` and enclose the angle `120°` (`2π / 3`), let `a₃ = -a₁ - a₂`, and let `Λ` be the
triangular lattice they span. The kagome lattice has the sites `Λ ∪ (Λ + a₁ / 2) ∪ (Λ - a₂ / 2)`
(`kagomeSites a₁ a₂`), two sites being nearest neighbours when their distance is `ℓ`
(`kagomeGraph ℓ a₁ a₂`). Then:

1. every site has exactly four nearest neighbours, and the bonds form corner-sharing triangles:
   each bond lies in exactly one triangle (its two ends have exactly one common neighbour), and
   each site lies in exactly two triangles;
2. for real hopping `t` there is a bounded self-adjoint operator `H` on `ℓ²` of the sites (one
   spin component; the spinful model acts in the same way on each spin) with
   `(H ψ)(v) = -t ∑_{u ∼ v} ψ(u)`;
3. on a finite set of sites, enumerated injectively by `f : Fin n → sites`, with the induced
   bonds, the matrix `⟪δ_{f i}, H δ_{f j}⟫` of `H` is the Hückel matrix `huckelMatrix 0 (-t)` of
   the induced graph, that is, `α = 0` and `β = -t`.

The sum over the neighbours is written as a `tsum`; by the first clause it is a sum of four
terms.

## Sources

- M. G. Yamada, T. Soejima, N. Tsuji, D. Hirai, M. Dincă and H. Aoki, *First-principles design of a half-filled flat band of the kagome lattice in two-dimensional metal-organic frameworks*, Phys. Rev. B 94, 081102(R) (2016), https://doi.org/10.1103/PhysRevB.94.081102, arXiv:1510.00164v3, Eq. (1) with `t₁ = t`, `t₂ = 0`, and Fig. 1(c); D. L. Bergman, C. Wu and L. Balents, *Band touching from real-space topology in frustrated hopping models*, Phys. Rev. B 78, 125104 (2008), https://doi.org/10.1103/PhysRevB.78.125104, arXiv:0803.3628v2, Eq. (1) and Fig. 1.
