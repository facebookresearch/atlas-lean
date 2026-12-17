# Single-sample gene-set enrichment score: distribution functions and sign

Let the
`N` genes `ι` of a sample have ranks `r i ∈ {1, …, N}`, let `S` be a signature of `n` genes with
`0 < n < N` (`S` and its complement `Sᶜ` nonempty), and let
`F_S k = #{i ∈ S | r i ≤ k} / n` and `F_{Sᶜ} k = #{i ∈ Sᶜ | r i ≤ k} / (N - n)`, so that
`ES S = ∑_{k = 1}^{N} (F_S k - F_{Sᶜ} k)`. Then:

1. `F_S` and `F_{Sᶜ}` are nondecreasing.
2. `F_S` and `F_{Sᶜ}` start at or above `0` and end at `1`: `0 ≤ F_S 1`, `0 ≤ F_{Sᶜ} 1` and
   `F_S N = F_{Sᶜ} N = 1`.
3. `ES S` is positive exactly when the genes of `S` sit, on average, nearer the top of the rank
   list than the other genes, and negative exactly when they sit nearer the bottom: `0 < ES S`
   exactly when `(1 / n) ∑_{i ∈ S} r i < (1 / (N - n)) ∑_{i ∉ S} r i`, and `ES S < 0` exactly
   when `(1 / (N - n)) ∑_{i ∉ S} r i < (1 / n) ∑_{i ∈ S} r i`.

(Yoshihara et al., *Nature Communications* 4 (2013), 2612, Methods, "ESTIMATE".)
