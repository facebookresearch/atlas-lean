# An affine map and negation reach every residue

**Lemma (Carr and O’Sullivan, Lemma 2.1, §2, pp. 2–3).** Let $n$ be a positive integer and $d$ an integer coprime to $n$. On $\mathbb Z/n\mathbb Z$, define $\phi(x)=1+dx$ and $\iota(x)=-x$. Every residue is obtained from $0$ by a finite sequence of applications of $\phi$ and $\iota$.

## Proof route

The proof writes $\phi^{-1}$ as a nonnegative power of $\phi$. The composite $\iota\circ\phi\circ\iota\circ\phi^{-1}$ sends $x$ to $x-2$. Iterating this translation reaches every residue when $n$ is odd. When $n$ is even, it reaches every even residue, and $\phi$ maps the even residues bijectively to the odd ones.

## Sources

- Richard Carr and Cormac O’Sullivan, [*On the linear independence of roots*](https://doi.org/10.1142/S1793042109002018), *Int. J. Number Theory* **5** (2009), no. 1, 161–171. [arXiv:math/0703522v2](https://arxiv.org/pdf/math/0703522v2), §2, pp. 2–3, Lemma 2.1 and its proof.
