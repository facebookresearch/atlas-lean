# Relative Szemerédi theorem on `ZMod N`

**Relative Szemerédi theorem on `ZMod N`** (Conlon–Fox–Zhao, Theorem 4.3; Green–Tao 2008).
For every `m` and `δ > 0` there are `c > 0`, `η > 0` and `N₀` such that for every `N ≥ N₀`
coprime to `(m + 1)!`, if `ν` satisfies the `(m + 2)`-linear forms condition with error `η` and
`0 ≤ f ≤ ν` has mean at least `δ`, then the density of `(m + 2)`-term progressions weighted by `f`
is at least `c`.

Proof (Section 7): the dense model theorem replaces `f` by `g : ZMod N → [0, 1]` close to it in
the arithmetic cut norm; the relative simplex counting lemma, through `faceCutNorm_apHypergraph`
and `expect_prod_apHypergraph_eq`, transfers the progression count of `g` given by the weighted
Szemerédi theorem back to `f`.
