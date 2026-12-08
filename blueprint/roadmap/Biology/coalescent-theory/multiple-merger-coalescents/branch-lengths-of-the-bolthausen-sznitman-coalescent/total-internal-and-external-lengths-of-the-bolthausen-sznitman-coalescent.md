# Total internal and external lengths of the Bolthausen–Sznitman coalescent

**Total, internal and external lengths of the Bolthausen–Sznitman coalescent** (Kersting,
Pardo and Siri-Jégousse 2014, Theorem 1, Corollary 1 and Proposition 2). For the
Bolthausen–Sznitman coalescent (`Λ = volume` on `[0, 1]`) of a sample of `n` genes, let `I⁽ⁿ⁾`
and `E⁽ⁿ⁾` be the internal and external branch lengths (`internalLength`, `externalLength`,
read in `ℝ` through `ENNReal.toReal`), functions of the steps of law `inputMeasure volume n`,
and let `μ ≥ 0` be a mutation rate per unit branch length (the source takes `μ > 0`; at `μ = 0`
there are no mutations and part 3 holds trivially). Under `mutationMeasure volume n μ`,
whose points are `(ω, (M_I⁽ⁿ⁾, M_E⁽ⁿ⁾))`, given the genealogy `ω` the numbers of mutations on the
internal and on the external branches are independent Poisson counts with means `μ I⁽ⁿ⁾(ω)` and
`μ E⁽ⁿ⁾(ω)` (`mutationKernel`, which reads an infinite length as `0`; the lengths are finite
almost surely here, as the module documentation explains). Then there is a probability measure
`ν` on `ℝ` with characteristic function `exp (-(π / 2) |θ| + iθ log |θ|)`, the law of the stable
random variable `Z` of index `1` (not strictly stable), such that, as `n → ∞`:

1. `(log n)² / n · I⁽ⁿ⁾ → 1` in probability: for every `ε > 0`,
   `P(|(log n)² / n · I⁽ⁿ⁾ - 1| ≥ ε) → 0`;
2. `(log n)² / n · E⁽ⁿ⁾ - log n - log log n` converges in distribution to `Z - 1`;
3. `(log n)² / n · M_I⁽ⁿ⁾ → μ` in probability, and
   `(log n)² / n · M_E⁽ⁿ⁾ - μ log n - μ log log n` converges in distribution to `μ (Z - 1)`.

The statement asserts the existence of such a `ν`. That `ν` is unique, as a characteristic
function determines its law (`MeasureTheory.Measure.ext_of_charFun`), is a consequence and not
part of the statement. At `n ≤ 1` the conventions `Real.log 0 = 0` and `x / 0 = 0` apply; they
concern finitely many `n` and do not affect the limits.

## Sources

- Götz Kersting, Juan Carlos Pardo, Arno Siri-Jégousse, "Total internal and external lengths of the Bolthausen-Sznitman coalescent", *Journal of Applied Probability* 51A (2014), 73–86, <https://doi.org/10.1239/jap/1417528468>; preprint arXiv:1302.1463, <https://doi.org/10.48550/arXiv.1302.1463>. Numbering of the arXiv version: Section 1 (Theorem 1.1, Corollary 1.2), Section 2 (Proposition 2.2), Section 3 (Proposition 3.1).
