# Equality of the images of two $k$-regular sequences is undecidable

Fix an integer $k\ge 2$ and a set $S\supseteq\mathbb N_0$. Given finite representations of two $k$-regular sequences $f,g$ with values in $S$, it is undecidable whether

$$
\{f(n):n\in\mathbb N_0\}=\{g(n):n\in\mathbb N_0\}.
$$

This is equality of sets of values, not termwise equality, which is decidable. In the reduction take $g(n)=n$. Its image is exactly $\mathbb N_0$, so an algorithm comparing the two images would decide Theorem I’s image problem for $f$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equality of the image with the nonnegative integers is undecidable](nonnegative-image.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §4.2, Corollary K and its proof; §2, Theorem A (termwise equality).
