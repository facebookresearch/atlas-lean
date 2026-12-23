# Genomic data analysis

In a finite-sample additive model, the three real design columns are ordered as intercept,
condition and batch, and the linear predictor (the mean on the model's scale) is `X.mulVec β`.
Whenever the condition and batch columns are identical (no assumption on the intercept column is needed here), the design
matrix has rank less than three. Moreover, every nonzero transfer `t` from the batch coefficient
to the condition coefficient preserves the linear predictor at every sample, keeps the
intercept fixed, and changes both separate coefficients. Thus the condition and batch effects
cannot be separately identified.

## Sources

- Love, Anders and Huber, DESeq2 1.46.0, "Model matrix not full rank", subsection "Linear combinations" (https://bioconductor.org/packages/3.20/bioc/vignettes/DESeq2/inst/doc/DESeq2.html); Holmes and Huber, §8.7.1, equation 8.1, with the interaction omitted (https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-lm); Axler, *Linear Algebra Done Right*, 4th ed., §3B, Definition 3.11 and Theorem 3.21 (https://linear.axler.net/LADR4e.pdf). The finite sample index supplies the finite-dimensional setting for rank–nullity; no independence of the remaining columns is assumed.
