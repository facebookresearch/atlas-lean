# Equality of the images of two $k$-regular sequences is undecidable

Fix an integer $k\ge 2$. Corollary K allows a set of term values $S\supseteq\mathbb N_0$. Even when the two input sequences $f,g$ have nonnegative terms and each is given by a base-$k$ linear representation with a row vector, a column vector and $k$ digit matrices over $\mathbb Z$, it is undecidable whether

$$
\{f(n):n\in\mathbb N_0\}=\{g(n):n\in\mathbb N_0\}.
$$

Termwise equality asks instead whether $f(n)=g(n)$ for every $n$. For linear representations with exact integer or rational entries in all matrices and vectors, this is decidable by testing whether the difference represents the zero sequence (Theorem A).

For equality of images, take $g(n)=n$. Its image is exactly $\mathbb N_0$, so an algorithm comparing the two images would decide Theorem I’s image problem for $f$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equality of the image with the nonnegative integers is undecidable](nonnegative-image.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §4.2, Corollary K and its proof; §2, Theorem A (termwise equality).
