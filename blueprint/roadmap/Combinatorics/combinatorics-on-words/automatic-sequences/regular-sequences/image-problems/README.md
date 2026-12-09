# Image and preimage problems for $k$-regular sequences

A finite description lets one compute any chosen term of a $k$-regular sequence. It need not tell whether the sequence ever takes the value zero. Krenn and Shallit use this distinction to study two kinds of sets: the image, which consists of the values taken, and the preimage of a value, which consists of the indices where it occurs.

Throughout, $k\ge 2$ is a fixed integer, $\mathbb N_0=\{0,1,2,\ldots\}$, and an input sequence is given by a linear representation or, equivalently, by finite kernel identities and initial values. The set $S$ in the decision problems specifies the allowed values, not a coefficient ring. The reductions use integer linear representations. The hard instances for Theorems H, I and L and Corollary K have nonnegative values; those for Theorem J take both signs.

## Decision problems

- [Theorem I: Does the image equal the nonnegative integers?](nonnegative-image.md)
- [Theorem J: Does the image equal the integers?](integer-image.md)
- [Corollary K: Do two sequences have the same image?](equal-images.md)
- [Theorem L: Does a value occur twice?](repeated-value.md)
- [Theorem H: Is the preimage of a value recognizable in base $k$?](regular-preimage.md)
- [Does a zero term occur?](zero-term.md)

## How the reductions encode a polynomial

- [Effective termwise addition](termwise-sum.md)
- [Effective termwise multiplication](termwise-product.md)
- [Polynomials in digit counts](digit-count-polynomials.md)
- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Encoding a Diophantine solution as a nonregular zero language](diophantine-zero-language.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018). Sections and theorem letters follow [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §§1.2–1.5 and 4.
