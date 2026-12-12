# Mismatch-profile formula and properties of the gapped k-mer kernel

Let `α` be a finite
alphabet with `b` letters, `l` a word length and `k` a number of informative positions; let
`K = gkmKernel l k` be the gkm-kernel and `f(S) = gkmFeature l k S` the feature vector of a
sequence `S`; and for sequences `S₁, S₂` let `uᵢ = lmer l S₁ i` (`i < n₁ = |S₁| + 1 - l`) and
`vⱼ = lmer l S₂ j` (`j < n₂ = |S₂| + 1 - l`) be their windows. The number of mismatches of two
`l`-mers is their Hamming distance, and division follows the convention `x / 0 = 0`. Then:

1. there are `C(l, k) b^k` gapped `k`-mers;
2. `0 ≤ K(S₁, S₂) ≤ 1` for all sequences `S₁, S₂`;
3. if `k ≤ l`, then `K(S, S) = 1` if and only if `S` has at least `l` letters;
4. two `l`-mers `u, v : Fin l → α` with exactly `m` mismatches match exactly `C(l - m, k)`
   gapped `k`-mers in common (the `(P, w)` with `u` and `v` both restricting to `w` on `P`), and
   `C(l - m, k) = 0` when `l - m < k`;
5. the mismatch-profile formula: for all sequences `S₁, S₂`,
   `⟨f(S₁), f(S₂)⟩ = ∑ᵢ ∑ⱼ h(uᵢ, vⱼ) = ∑_{m=0}^{l-k} N_m(S₁, S₂) C(l - m, k)`, where
   `h(uᵢ, vⱼ)` is the number of gapped `k`-mers matched by both `uᵢ` and `vⱼ`, and the mismatch
   profile `N_m(S₁, S₂)` is the number of pairs `(i, j)` whose windows have exactly `m`
   mismatches;
6. `K` is a positive-definite kernel (`IsPosDefKernel`): each of its kernel matrices is positive
   semidefinite;
7. evaluation needs only the pairs of windows: charging one operation for the mismatch count of
   each pair `(i, j)` and nothing for the rest (reading windows, comparing the count `m` with
   `l - k`, additions, the values `C(l - m, k)`), the computation in Cslib's cost monad `TimeM`
   that runs over all pairs, skips those with more than `l - k` mismatches and adds
   `C(l - m, k)` for the others returns `⟨f(S₁), f(S₂)⟩` with exactly `n₁ n₂` operations; and a
   pair with `m` mismatches, `l - k < m ≤ l`, contributes `C(l - m, k) = 0`;
8. the coefficients decrease in `m`: `m ↦ C(l - m, k)` is antitone, and strictly decreasing on
   `0 ≤ m ≤ l - k + 1` when `1 ≤ k ≤ l`; and `C(l - m, k) > 0` for `m ≤ l - k` when `k ≤ l`;
9. for `k = l`, the coefficients are `C(l, l) = 1` and `C(l - m, l) = 0` for `1 ≤ m ≤ l`, and
   the kernel `gkmKernel l l` is the normalized contiguous `l`-spectrum kernel:
   `gkmKernel l l S₁ S₂ = ⟨Φ(S₁), Φ(S₂)⟩ / √(⟨Φ(S₁), Φ(S₁)⟩ ⟨Φ(S₂), Φ(S₂)⟩)` for all sequences
   `S₁, S₂`, where `Φ(S)` gives each word `s ∈ α^l` its number of occurrences among the windows
   of `S` and the inner products sum over all `s ∈ α^l`; both sides divide with `x / 0 = 0`, so
   both are `0` when `S₁` or `S₂` has fewer than `l` letters.

## Sources

- M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, *Enhanced regulatory sequence prediction using gapped k-mer features*, PLoS Comput. Biol. 10 (2014), e1003711, Results: the number of gapped `k`-mers before Eq. (1) (item 1, for DNA), Eq. (1) and the sentence after it (item 2, and `K(S, S) = 1`), Eqs. (2)–(4) (items 4 and 5), and the `O(N² L²)` operations of mismatch counting for `N` sequences of average length `L` in the second paragraph after Eq. (4) (the unit of item 7). The equivalence in item 3, the cost model of item 7 and items 6, 8 and 9 are not in the source.
