# Expected expression by genotype and allelic fold change in the additive model

Let a
haplotype carrying the reference allele of a cis-regulatory variant contribute `c > 0` to the
expression of the gene and one carrying the alternative allele contribute `k * c`, with `k > 0`,
and let `e : ℕ → ℝ` give the expected expression of an individual with `g ≤ 2` alternative
alleles, `e g = (2 - g) * c + g * k * c`. Then:

* `e 0 = 2 * c`, `e 1 = (1 + k) * c` and `e 2 = 2 * k * c`;
* the allelic fold change is `allelicFoldChange c (k * c) = log₂ k = log₂ (e 2 / e 0)`, and
  `2 ^ allelicFoldChange c (k * c) = k`;
* in a heterozygote the ratio of the expression of the alternative allele to that of the reference
  allele is `(k * c) / c = k`, whose logarithm to base `2` is again the allelic fold change.

## Sources

- P. Mohammadi, S. E. Castel, A. A. Brown and T. Lappalainen, *Quantifying the regulatory effect size of cis-acting genetic variation using allelic fold change*, Genome Research 27 (2017), 1872–1884, Results, "Additive model of regulation" (Eqs. 1–4) and Box 1, and Methods (Eqs. 8 and 10), <https://doi.org/10.1101/gr.216747.116>.
