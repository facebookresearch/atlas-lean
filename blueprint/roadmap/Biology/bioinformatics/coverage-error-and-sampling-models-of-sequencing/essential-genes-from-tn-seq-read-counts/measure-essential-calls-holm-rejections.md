# Family-wise error of the maximal-stringency calls

Let `P` be a measure on `Ω`, `ν₁` a
probability measure and `ν₂` a measure on `ℝ`, `N` the site numbers and `n₁`, `n₂ : Fin m → Ω → ℕ`
the read totals of `m` genes in two replicates, and `H0` a set of genes whose first-replicate
totals have the null laws: `HasLaw (n₁ g) (nullLaw ν₁ (N g)) P` for `g ∈ H0`. Then for
`0 ≤ α ≤ 1`, the `P`-measure of the set of `ω` where
`essentialCalls holmRejections α ν₁ ν₂ N (fun g => n₁ g ω) (fun g => n₂ g ω)` meets `H0` is at
most `ENNReal.ofReal α`.

## Sources

- B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080, SI Appendix, "Calling essential genes" (Holm–Bonferroni at `α = 0.05`), derived.
