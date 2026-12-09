# Image and preimage problems for $k$-regular sequences

A finite description lets one compute any chosen term of a $k$-regular sequence. It need not tell whether the sequence ever takes the value zero. Krenn and Shallit use this distinction to study two kinds of sets: the image, which consists of the values taken, and the preimage of a value, which consists of the indices where it occurs.

Fix an integer $k\ge 2$ and write $\mathbb N_0=\{0,1,2,\ldots\}$. Krenn and Shallit state the decision problems for sequences “over $S$”: $S$ is the set of allowed **term values**, not the ring from which a machine reads its coefficients. They take $S\supseteq\mathbb N_0$ in Theorems H, I and L and Corollary K, and $S\supseteq\mathbb Z$ in Theorem J.

The reductions already work with **integer linear representations**. The input consists of a row vector $v$, a column vector $w$ and $k$ square matrices $M_0,\ldots,M_{k-1}$ of matching size, all with exact integer entries. If $(n)_k=d_{s-1}\cdots d_0$ is the standard base-$k$ expansion, then $f(n)=vM_{d_0}\cdots M_{d_{s-1}}w$; the empty expansion gives $f(0)=vw$. Equivalently, one may give finite integer kernel identities and initial values, as in §1.4. In H, I, K and L the reductions yield only nonnegative terms, although representation entries may be negative. In J the constructed sequence takes both positive and negative integer values.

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
