# Identical condition and batch columns

In an additive model with intercept, condition and batch, let $X$ be the real design matrix with rows $(1, c_i, b_i)$ for $n$ samples, with $n$ any nonnegative integer. The linear predictor on the model’s additive scale is $X\beta$ for real coefficients $\beta = (\beta_0, \beta_1, \beta_2)$. Suppose the condition and batch columns of $X$ are identical, $c_i = b_i$ for every $i$. Then $X$ has rank less than $3$: it does not have full column rank. Moreover, for every $\beta$ and every real $t \ne 0$, the coefficients $(\beta_0, \beta_1 + t, \beta_2 - t)$ give the same linear predictor as $\beta$ at every sample, with the same intercept and different condition and batch coefficients, so the linear predictor cannot determine the separate condition and batch coefficients. No independence of the other columns or binary coding of the entries is assumed. This is the identical-column case in the DESeq2 vignette’s “Linear combinations” example.

## Expansion

**Derived exercise: find the whole ambiguity, then remove it.** Let $X$ have real rows $(1,c_i,b_i)$ for finitely many binary pairs. A difference $h$ between coefficient triples gives the same fitted means precisely when $Xh=0$. Work this out for two designs:

1. If every $c_i=b_i$ and both levels occur, the row $(1,0,0)$ forces $h_0=0$, and $(1,1,1)$ then forces $h_1+h_2=0$. Conversely, every $(0,t,-t)$ annihilates both rows. Thus the kernel is exactly $\{(0,t,-t):t\in\mathbb R\}$ and rank–nullity gives rank two. At intercept $2$, slopes $(3,0)$ and $(1,2)$ both give means $2,5$. If only $(1,1)$ is measured, the single equation leaves a plane, not this line.
2. If all four binary pairs occur, use the three rows for $(0,0),(1,0),(0,1)$. Subtracting the first row from each of the next two gives a minor of determinant $1$. Hence the kernel is zero and the rank is three. The remaining row is not needed for rank. Comparing its observed mean with the one predicted from the other three checks the additive mean model. Full crossing is sufficient, not necessary.

The exact kernels, ranks and minor here are calculations for the exercise. They concern the mean $X(\alpha,\beta,\gamma)^\top$, not causal effects or precision.

## Sources

- Love, Anders and Huber, [DESeq2 1.46.0, “Model matrix not full rank,” subsection “Linear combinations”](https://bioconductor.org/packages/3.20/bioc/vignettes/DESeq2/inst/doc/DESeq2.html#model-matrix-not-full-rank), give the identical batch and condition columns and state that their separate effects cannot be fit.
- For the exercise, Holmes and Huber, [§8.7.1, equation 8.1](https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-lm), give the two-factor mean (omit the interaction for an additive model). Use [rank–nullity](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), Axler, [*Linear Algebra Done Right*, 4th ed., §3B, Definition 3.11 and Theorem 3.21](https://linear.axler.net/LADR4e.pdf), after computing the kernel.
