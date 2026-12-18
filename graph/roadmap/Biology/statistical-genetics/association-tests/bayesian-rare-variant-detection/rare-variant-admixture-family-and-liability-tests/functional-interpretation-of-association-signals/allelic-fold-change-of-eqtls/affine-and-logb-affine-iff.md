# Linear and logarithmic scales of the additive model

Let a
haplotype carrying the reference allele of a cis-regulatory variant contribute `c > 0` to the
expression of the gene and one carrying the alternative allele contribute `k * c`, with `k > 0`,
and let `e : ℕ → ℝ` give the expected expression of an individual with `g ≤ 2` alternative
alleles, `e g = (2 - g) * c + g * k * c`. Then:

* `e g = 2 * c + (k - 1) * c * g` for every `g ≤ 2`, an affine function of the number of
  alternative alleles, with intercept `2 * c` and slope `(k - 1) * c`;
* `log₂ (e g)` is an affine function of `g ∈ {0, 1, 2}`, that is `log₂ (e g) = α + β * g` for
  some real `α` and `β` and every `g ≤ 2`, exactly when `k = 1`.

## Sources

- P. Mohammadi, S. E. Castel, A. A. Brown and T. Lappalainen, *Quantifying the regulatory effect size of cis-acting genetic variation using allelic fold change*, Genome Research 27 (2017), 1872–1884, Fig. 1 and Methods (Eqs. 10–12 and 17), which observe that expression is linear in the number of alternative alleles and that log₂-transformed expression is not, <https://doi.org/10.1101/gr.216747.116>.
