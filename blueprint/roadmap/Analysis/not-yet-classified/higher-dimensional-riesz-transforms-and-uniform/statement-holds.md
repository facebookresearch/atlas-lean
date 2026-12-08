# Statement holds

`statement` in full, as a statement: for all `d` and `n` with `0 < n < d` and `n ≠ d - 1`, every
`E ⊆ ℝᵈ` that is `n`-Ahlfors regular for `hausdorffOn d n E` (the `n`-dimensional Hausdorff measure
restricted to `E`; `AhlforsRegular d n E`) and whose `ε`-truncated Riesz transforms, with kernel
`(x - y) / ‖x - y‖ ^ (n + 1)`, are bounded on `L²(hausdorffOn d n E)` uniformly in `ε > 0`
(`RieszTransformsBounded d n E`) is `UniformlyRectifiable d n E`: `AhlforsRegular d n E` together
with `HasBigPiecesOfLipschitzImages d n E` (some `θ, M > 0` such that for every `x ∈ E` and
`0 < r ≤ diam E` some `M`-Lipschitz map `g` from the radius-`r` ball about `0` in `ℝⁿ` has
`θ rⁿ ≤ hausdorffOn d n E (ball x r ∩ range g)`).

Dąbrowski (2022, §1) writes: "The famous David–Semmes problem asks whether the L² boundedness of a
single SIO, the Riesz transform, is already sufficient for uniform rectifiability. It was shown that
the answer is affirmative for n = 1 in [43], for n = d − 1 in [46], and the problem is open for
other n." There [43] is Mattila, Melnikov and Verdera (1996) and [46] is Nazarov, Tolsa and Volberg
(2014). OpenAI's preprint "Riesz transforms and uniform rectifiability in higher codimension"
(OpenAI Math Release, 24 September 2026; unrefereed) claims a proof for `d ≥ 4` and `2 ≤ n ≤ d - 2`,
stating in its abstract that this "gives a positive answer to the David-Semmes Riesz-transform
question".

## Sources

- G. David and S. Semmes, Singular integrals and rectifiable sets in ℝⁿ: au-delà des graphes lipschitziens, Astérisque 193 (1991), http://www.numdam.org/item?id=AST_1991__193__1_0; P. Mattila, M. S. Melnikov and J. Verdera, The Cauchy integral, analytic capacity, and uniform rectifiability, Ann. of Math. (2) 144(1) (1996), 127–136, https://doi.org/10.2307/2118585; F. Nazarov, X. Tolsa and A. Volberg, On the uniform rectifiability of AD-regular measures with bounded Riesz transform operator: the case of codimension 1, Acta Math. 213(2) (2014), 237–321, https://doi.org/10.1007/s11511-014-0120-7; D. Dąbrowski, Cones, rectifiability, and singular integral operators, Rev. Mat. Iberoam. 38(4) (2022), 1287–1334, §1, https://doi.org/10.4171/RMI/1301.
