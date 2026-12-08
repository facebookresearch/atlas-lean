# Statement holds

`statement` in full, as a statement: for every `n`, every `p` with `0 ≤ p < 1`, all origin-symmetric
convex bodies `K` and `C` in `Ambient n` (compact convex sets with nonempty interior) and every
`t ∈ [0, 1]`, `volume (lpCombination p t K C) ≥ volume K ^ (1 - t) * volume C ^ t`. Here
`lpCombination p t K C` is the Wulff body `{x | ⟪x, u⟫ ≤ f u for every unit vector u}` of
`f u = ((1 - t) * h_K(u) ^ p + t * h_C(u) ^ p) ^ (1 / p)`, and of
`f u = h_K(u) ^ (1 - t) * h_C(u) ^ t` when `p = 0`, where `h_K(u) = sSup {⟪x, u⟫ | x ∈ K}`.

Milman (2025, §1; arXiv:2104.12408v5) writes, of the "Even log-Brunn–Minkowski Conjecture" of
Böröczky, Lutwak, Yang and Zhang: "The even log-Brunn–Minkowski conjecture (a.k.a. log-Minkowski
conjecture) is known to hold in the plane [18] …, but remains open in general for n ≥ 3." There [18]
is Böröczky, Lutwak, Yang and Zhang (2012). OpenAI's preprint "The logarithmic Brunn–Minkowski
conjecture" (OpenAI Math Release, 23 September 2026; unrefereed) states in its abstract: "We prove
the logarithmic Brunn–Minkowski conjecture for arbitrary origin-symmetric convex bodies in every
dimension."

## Sources

- E. Milman, Centro-affine differential geometry and the log-Minkowski problem, J. Eur. Math. Soc. 27(2) (2025), 709–772, §1, https://doi.org/10.4171/JEMS/1386; K. J. Böröczky, E. Lutwak, D. Yang and G. Zhang, The log-Brunn–Minkowski inequality, Adv. Math. 231(3-4) (2012), 1974–1997, https://doi.org/10.1016/j.aim.2012.07.015; OpenAI, The logarithmic Brunn–Minkowski conjecture (manuscript, 23 September 2026), openai/math commit 231fff3d84, https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf, abstract.
