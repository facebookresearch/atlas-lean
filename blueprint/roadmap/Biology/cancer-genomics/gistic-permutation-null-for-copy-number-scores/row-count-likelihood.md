# Row-count likelihood of the generative mutual exclusivity model

The probability `pₖ` of
one specific observed row of `n` genes with exactly `k` ones (`0 ≤ k ≤ n`):
`pₖ = (1 - γ) αᵏ (1 - α)ⁿ⁻ᵏ + (γ / n) (k (1 - β) dᵏ⁻¹ (1 - d)ⁿ⁻ᵏ + (n - k) β dᵏ (1 - d)ⁿ⁻ᵏ⁻¹)`,
with `d = δ (1 - β) + (1 - δ) α` (`nonExclusiveObservedProb`). The first term is an uncovered
patient, in whom every one is a false positive; in the second, the exclusive gene is one of the
`k` observed ones or one of the `n - k` observed zeros. For `1 ≤ k ≤ n - 1` this is the source's
`(1 - γ) αᵏ (1 - α)ⁿ⁻ᵏ + (γ / n) dᵏ⁻¹ (1 - d)ⁿ⁻ᵏ⁻¹ (k (1 - β) (1 - d) + (n - k) β d)`; the form
here also covers `k = 0` and `k = n` without negative exponents (exponents are natural numbers,
and the truncated `k - 1` and `n - k - 1` occur only in terms with the factor `k`, respectively
`n - k`, equal to zero).

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, equation (1), and Text S1, equation (2).
