# Image and preimage problems for $k$-regular sequences

A finite description lets one compute any chosen term of a $k$-regular sequence. It need not tell whether the sequence ever takes the value zero. The image consists of the values the sequence takes; the preimage of a value consists of the indices where it occurs.

Fix an integer $k\ge 2$ and write $\mathbb N_0=\{0,1,2,\ldots\}$. Krenn and Shallit use $S$ for the set of allowed term values, not for the ring of coefficients of a representation (not read; unverified). They take $S\supseteq\mathbb N_0$ in Theorems H, I and L and Corollary K, and $S\supseteq\mathbb Z$ in Theorem J.

The reductions can be given by integer linear representations: a row vector $v$, a column vector $w$ and $k$ square matrices $M_0,\ldots,M_{k-1}$ of matching size. If $(n)_k=d_{s-1}\cdots d_0$ is the standard expansion, then $f(n)=vM_{d_0}\cdots M_{d_{s-1}}w$. The empty expansion gives $f(0)=vw$. Section 1.4 also allows kernel identities with initial values.

## Decision problems

- [Theorem I: Does the image equal the nonnegative integers?](nonnegative-image.md)
- [Theorem J: Does the image equal the integers?](integer-image.md)
- [Corollary K: Do two sequences have the same image?](equal-images.md)
- [Theorem L: Does a value occur twice?](repeated-value.md)
- [Theorem H: Is the preimage of a value recognizable in base $k$?](regular-preimage.md)
- [Does a zero term occur?](../powers-and-palindromes/zero-term-problem.md)

## How the reductions encode a polynomial

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Encoding a Diophantine solution as a nonregular zero language](diophantine-zero-language.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018). Sections and theorem letters follow [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §§1.2–1.5 and 4. (not read; unverified)
