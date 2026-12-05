# Rank of a two-factor additive design

When binary condition and batch coincide, a change in the condition coefficient can be canceled by an opposite change in the batch coefficient. Observing both factors crossed removes this ambiguity for an additive mean.

For a finite list of measured rows with $c_i,b_i\in\{0,1\}$, let $X$ have real rows $(1,c_i,b_i)$. If $c_i=b_i$ for every row and both levels occur, then $\ker X=\{(0,t,-t):t\in\mathbb R\}$ and $X$ has rank two. If each of $(0,0),(1,0),(0,1),(1,1)$ occurs, $\ker X=\{0\}$ and $X$ has rank three. These are claims about the mean $X(\alpha,\beta,\gamma)^\top$, not causal effects or the precision of its fitted coefficients.

## Idea and exercise

Apply the rows to a difference of two coefficient triples. In the diagonal design the first row type forces the intercept difference to zero, the second forces the two slope differences to sum to zero. For example, at intercept $2$, slopes $(3,0)$ and $(1,2)$ both fit means $2,5$ at the two observed row types. With all four types present, the first three rows listed above have determinant $1$: subtract the first from the other two. The fourth is a check on additivity, not a fourth independent column. Full crossing is sufficient, not necessary. With only $(1,1)$ left, even the intercept can vary: the null space is then a plane.

## Depends on

None.

## Proof depends on

- [Rank–nullity for a finite-dimensional domain](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

Holmes and Huber, [*Modern Statistics for Modern Biology*, §8.7.1, What is a multifactorial design?](https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-lm), equation 8.1: set the interaction coefficient to zero for the additive model. Love, Anders and Huber, [DESeq2 1.46.0, “Model matrix not full rank,” subsection “Linear combinations”](https://bioconductor.org/packages/3.20/bioc/vignettes/DESeq2/inst/doc/DESeq2.html#model-matrix-not-full-rank), give the identical-column failure and a balanced design. The rank statements specialize Axler, [*Linear Algebra Done Right*, 4th ed., §3B, Definition 3.11 and Theorem 3.21](https://linear.axler.net/LADR4e.pdf): solve $Xh=0$ using the rows above; subtract its nullity from the three-dimensional domain dimension.
