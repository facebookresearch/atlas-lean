# A zero digit matrix relates growth to the joint spectral radius

Let $K\ge 2$ be an integer, and let $F_0,\ldots,F_{K-1}$ be square matrices of a common positive dimension over a subring of the real algebraic numbers, with $F_0=0$. Write $F(n)$ for the product along the standard base-$K$ digits, least significant first, with $F(0)=I$. For any $b>0$, the joint spectral radius of $\{F_1,\ldots,F_{K-1}\}$ is at most $b$ if and only if, for every $\varepsilon>0$,

$$
\|F(n)\|\in O\!\left(n^{\log_K b+\varepsilon}\right)\quad(n\to\infty).
$$

Here the joint spectral radius is the limit of the $s$th roots of the maximum norms of all length-$s$ products, using a fixed submultiplicative matrix norm. In particular, the threshold $b=1$ asks whether the digit products are $O(n^\varepsilon)$ for **every** positive $\varepsilon$.

## Depends on

- [The digit-matrix product of zero is the identity](k-digit-matrix-prod-zero.md)
- [Joint spectral radius of a finite matrix set](../../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/boundedness-of-matrix-products/joint-spectral-radius.md)
- [The joint spectral radius is a norm-independent limit](../../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/boundedness-of-matrix-products/joint-spectral-radius-limit.md)

## Proof depends on

None.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), Proposition 3.6 (upper-bound criterion) and Corollary G with their proofs.
