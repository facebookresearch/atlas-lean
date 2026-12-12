# Orientational and co-orientational order parameters of planar fibers

Let `n ≥ 1`. For
fiber orientation angles `φ₁, …, φₙ`, with unit pseudo-vectors `kᵢ = (cos φᵢ, sin φᵢ)`, mean
order tensor `T = ⟨2 kᵢ kᵢᵀ⟩ - I` and orientational order parameter `OOP = λmax(T)`, where
`⟨·⟩` is the average over `i`:

1. `T = !![⟨cos 2φᵢ⟩, ⟨sin 2φᵢ⟩; ⟨sin 2φᵢ⟩, -⟨cos 2φᵢ⟩]` and
   `OOP = √(⟨cos 2φᵢ⟩² + ⟨sin 2φᵢ⟩²)`;
2. `0 ≤ OOP ≤ 1`, and `OOP = 1` if and only if the fibers are aligned: some angle `θ` has
   `φᵢ - θ ∈ πℤ` for every `i`; if `n ≥ 2`, the evenly spread angles `φ₀ + i π / n`,
   `i = 0, …, n - 1`, have `OOP = 0`;
3. some angle `ψ` has a pseudo-vector `(cos ψ, sin ψ)` that is an eigenvector of `T` for `OOP`,
   and the rotated angles `φᵢ - ψ` have mean order tensor `!![OOP, 0; 0, -OOP]`;
4. angles `φ'ᵢ` whose pseudo-vectors are `± kᵢ`, with any signs, have the same mean order tensor
   and the same `OOP`; angles `φ'ᵢ` whose pseudo-vectors are `R(ν) kᵢ`, for one rotation matrix
   `R(ν)` (`planarRotation ν`), have the same `OOP`.

For two fiber families at the same `n` sites, with orientation angles `αᵢ` and `βᵢ`, unit
pseudo-vectors `pᵢ = (cos αᵢ, sin αᵢ)` and `qᵢ = (cos βᵢ, sin βᵢ)`, relative orientations
`fᵢ = (pᵢ · qᵢ, p_{i,x} q_{i,y} - p_{i,y} q_{i,x})`, their mean order tensor
`T_PQ = ⟨2 fᵢ fᵢᵀ⟩ - I` and co-orientational order parameter `COOP = λmax(T_PQ)`:

5. `fᵢ = (cos θᵢ, sin θᵢ)` for the relative angles `θᵢ = βᵢ - αᵢ`, and `COOP` is the `OOP` of
   the angles `θᵢ`;
6. `COOP = ⟨f_{i,x}²⟩ + ⟨f_{i,y}²⟩ - 1 + √((⟨f_{i,x}²⟩ - ⟨f_{i,y}²⟩)² + 4 ⟨f_{i,x} f_{i,y}⟩²)`;
7. `T_PQ` has an eigenvector `n̂` with `n̂ · n̂ = 1` for the eigenvalue `COOP`, and every such
   `n̂` has `COOP = ⟨2 (fᵢ · n̂)²⟩ - 1`;
8. angles `α'ᵢ` and `β'ᵢ` whose pseudo-vectors are `p'ᵢ = ± pᵢ` and `q'ᵢ = ± qᵢ`, with any
   signs, or `p'ᵢ = R(μ) pᵢ` and `q'ᵢ = R(ν) qᵢ`, for one angle `μ` and one angle `ν`, have the
   same `COOP`, and swapping the two families leaves `COOP` unchanged;
9. `COOP = 1` when the two families have the same angles, and `0 ≤ COOP ≤ 1`.

## Sources

- N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker and A. Grosberg, *Metrics for assessing cytoskeletal orientational correlations and consistency*, PLoS Comput. Biol. 11 (2015), e1004190, Results ("Theoretical Results"): the definitions (Eqs. (1)–(6)), items 6 and 7 (Eqs. (8) and (7)), the invariance of `COOP` under sign changes and swapping (Theorem 1) and under a rotation of `Q` (Theorem 2), and `COOP = 1` for a family compared with itself (Theorem 3); it states that `OOP` ranges from `0`, for isotropic fibers, to `1`, for aligned ones, and that `COOP` was designed to range between `0` and `1`. Its Supplemental Text S1 writes `OOP = ⟨cos 2(φᵢ - ψ)⟩` for the angle `ψ` of a director, identifies `OOP` with `√(⟨sin 2φᵢ⟩² + ⟨cos 2φᵢ⟩²)` and shows its invariance under sign changes.
