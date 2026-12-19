# Prestable `n`-marked curves of genus `g`

Let `k` be a field, `C` a `k`-scheme and
`p₁, …, pₙ : Spec k ⟶ C` morphisms. Then `(C; p₁, …, pₙ)` is a prestable `n`-marked curve of
arithmetic genus `g` if `C` is proper over `k`, connected, reduced and of dimension one, has at
worst nodes (`MarkedCurveStabilization.IsNodal`: étale locally it maps étale to the standard
node `xy = 0`), and has `h¹(C, 𝒪_C) = g`, and if each `p_i` is a `k`-point of `C` (a section of
`C ⟶ Spec k`) at a smooth point (`IsSmoothPoint`), with the points of distinct markings
distinct. The sources take `k` algebraically closed; the hypothesis `IsAlgClosed k` is kept
although the definition does not use it.

## Sources

- Knudsen (1983), §1, Definition 1.1, conditions (i)–(iii) and (v); Deligne and Mumford (1969), §1, Definition 1.1, for `n = 0`.
