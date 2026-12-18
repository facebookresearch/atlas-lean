# Equality of the images of two $k$-regular sequences is undecidable

Fix an integer $k\ge 2$ and a set of allowed term values $S\supseteq\mathbb N_0$. Given two finitely represented $k$-regular sequences $f$ and $g$ over $S$, it is undecidable whether

$$
\{f(n):n\in\mathbb N_0\}=\{g(n):n\in\mathbb N_0\}.
$$

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equality of the image with the nonnegative integers is undecidable](nonnegative-image.md)

## Remarks

Krenn and Shallit's proof (§4.2, Corollary K), paraphrased (not read; unverified): fix $g(n)=n$. Its image is $\mathbb N_0$, so comparing the images of $f$ and $g$ would decide the image problem of Theorem I.

Termwise equality asks a different question: must $f(n)=g(n)$ at every index? For linear representations with exact integer or rational entries, one can minimize a representation of the difference and test whether it has rank zero. This is the argument of Krenn and Shallit (§2, Theorem A) (not read; unverified); the integer and rational cases described here are narrower than the theorem's stated scope.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §4.2, Corollary K and its proof; §2, Theorem A and its proof (termwise equality). (not read; unverified)
