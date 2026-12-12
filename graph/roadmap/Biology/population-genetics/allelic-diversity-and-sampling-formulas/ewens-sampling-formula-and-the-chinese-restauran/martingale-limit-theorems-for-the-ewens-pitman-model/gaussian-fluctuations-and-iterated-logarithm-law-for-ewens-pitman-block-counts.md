# Gaussian fluctuations and iterated-logarithm law for Ewens–Pitman block counts

Let `0 < α < 1` and `θ > -α`, and let `x` be the path of allelic partitions of the Ewens–Pitman urn (`law`), with
`K_n = (x n).parts.card` blocks after `n` draws, of which `K_{r,n} = (x n).parts.count r` have
size `r`. Then:

1. almost surely `K_n / n^α` converges to the `α`-diversity `S = diversity α x`, and `S > 0`;
   for every `p ∈ ℕ`, `E[S^p] = Γ(θ + 1) Γ(θ / α + p + 1) / (Γ(θ / α + 1) Γ(θ + p α + 1))`, the
   moments of the generalized Mittag-Leffler law (7) of Bercu and Favaro, computed in their
   proof of Theorem 2.1;
2. `(K_n - n^α S) / √K_n` converges in distribution to the standard Gaussian law;
3. almost surely `(K_n - n^α S) / √(2 K_n log log n)` has limit superior `1` and limit
   inferior `-1`;
4. for every `r ≥ 1`: almost surely `K_{r,n} / n^α` converges to `p_α(r) S`, where
   `p_α(r) = blockFreq α r`; `(K_{r,n} - A_{r,n} / b_{r,n}) / √K_{r,n}` converges in
   distribution to the standard Gaussian law, where `A_{r,n} / b_{r,n} = centering α θ r x n`;
   and almost surely `(K_{r,n} - A_{r,n} / b_{r,n}) / √(2 n^α log log n)` has limit superior
   `√(p_α(r) S)` and limit inferior `-√(p_α(r) S)`.

## Sources

- Bernard Bercu and Stefano Favaro, "A martingale approach to Gaussian fluctuations and laws of iterated logarithm for Ewens–Pitman model", *Stochastic Processes and their Applications* 178 (2024), 104493, <https://doi.org/10.1016/j.spa.2024.104493>. Numbering as in the preprint arXiv:2404.07694v2, <https://arxiv.org/abs/2404.07694v2>: Theorems 2.1 (almost-sure limit), 2.3 (Gaussian fluctuations) and 2.4 (iterated logarithm) for $K_n$, and Theorems 3.1, 3.3 and 3.4 for $K_{r,n}$.
