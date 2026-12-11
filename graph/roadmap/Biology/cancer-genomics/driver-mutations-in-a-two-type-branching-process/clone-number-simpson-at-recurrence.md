# Clone number and Simpson index at tumour recurrence

Let the birth and death rates
satisfy `r₀ ≥ 0`, `d₁ ≥ 0`, `λ₀ = r₀ - d₀ < 0` and `λ₁ = r₁ - d₁ > 0`, and let `0 < α < 1`.
Under `noiseLaw`:

1. the resistant population has mean `E[Z₁ⁿ(t)] = Φ₁ⁿ(t)` for every `n` and every `t ≥ 0`,
   where `Φ₁ⁿ(t) = n^(1-α) e^(λ₁ t) (1 - e^((λ₀-λ₁) t)) / (λ₁ - λ₀)` (`meanResistant`);
2. the solution `ζ_n` of `Φ₁ⁿ(t) = n` (`recurrenceScale`) satisfies `ζ_n ∼ (α / λ₁) log n`;
3. for every `ε > 0` and `u < (1 - α) / 2`, `P(n^u |γ_n - ζ_n| > ε) → 0`;
4. for every `ε > 0` and `u < min ((1 - α) / 2) (-λ₀ α / (2 λ₁))`,
   `P(n^u |I_n(γ_n) / n^(1-α) + λ₁ / (λ₀ r₁)| > ε) → 0`;
5. for every `ε > 0` and `u < min ((1 - α) / 2) (min (-λ₀ α / (2 λ₁)) α)`, the same holds for
   the number `Î_n(γ_n)` of clones alive at `γ_n`;
6. for every `ε > 0` and `u < min (α / 4) ((1 - α) / 4)`,
   `P(n^u |n^(1-α) R_n(γ_n) - 2 r₁ (λ₁ - λ₀)² / (λ₁ (2 λ₁ - λ₀))| > ε) → 0`.

In items 3 to 6 the source's recurrence time is infinite when the resistant population never
reaches `n`, so each deviation event includes that event (`¬ Recurs`).

## Sources

- K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient, single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5) (2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1: Section 2.1 and Eq. (2.1) with `β = 1` (model and recurrence time), Section 2.2 and Eq. (2.2) (clone numbers and Simpson index), Section 2.3 and Eq. (2.3) (`Φ₁ⁿ`, `ζ_n`), Theorem 1 and Eq. (3.1) (item 3), Theorem 2 and Eq. (3.2) (item 4), Corollary 1, Eq. (3.3) and Proposition 1 (item 5), Theorem 3, Eq. (3.6) and Lemma 5 of Section 6.4 (item 6).
