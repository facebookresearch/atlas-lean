# Moderate-density parity-check (MDPC) and QC-MDPC codes

An $(n, r, w)$-MDPC code is a binary linear $[n, n-r]$ code admitting a parity-check matrix $H \in \mathbb{F}_2^{r \times n}$ of constant row weight $w = O(\sqrt{n \log n})$; a QC-MDPC code takes $H$ to be a block-row of circulant matrices over $\mathbb{F}_2[X]/(X^r - 1)$, achieving compact $O(r)$-bit keys.

Let $n > r \ge 1$ and $1 \le w \le n$ be positive integers.

1. **MDPC code:** A binary linear $[n, k]$ code $C \subseteq \mathbb{F}_2^n$ of codimension $r = n - k$ is an **$(n, r, w)$-moderate-density parity-check (MDPC) code** if it possesses a parity-check matrix $H \in \mathbb{F}_2^{r \times n}$ every row of which has Hamming weight $w$, where $w = \Theta(\sqrt{n \log n})$ (intermediate between LDPC codes where $w = O(1)$ and random dense codes where $w = \Theta(n)$).
2. **QC-MDPC code:** Suppose $n = n_0 r$ for an integer $n_0 \ge 2$ (commonly $n_0 = 2$ with $r$ prime such that $2$ is primitive modulo $r$, making $(X^r - 1)/(X - 1)$ irreducible over $\mathbb{F}_2$). An **$(n_0 r, r, w)$-quasi-cyclic MDPC (QC-MDPC) code** is an MDPC code whose parity-check matrix has the block-circulant form

$$
H = \begin{pmatrix} H_0 & H_1 & \cdots & H_{n_0 - 1} \end{pmatrix} \in \mathbb{F}_2^{r \times n_0 r},
$$

where each $H_i$ is an $r \times r$ binary circulant matrix identified with a polynomial $h_i(X) \in \mathbb{F}_2[X]/(X^r - 1)$ of weight $w_i$ satisfying $\sum_{i=0}^{n_0 - 1} w_i = w$ (typically $w_i \approx w / n_0$ odd so $H_{n_0 - 1}$ is invertible modulo $X^r - 1$).

Choosing $w = \Theta(\sqrt{n \log n})$ simultaneously ensures that $H$ is sparse enough for iterative bit-flipping decoding of $t = \Theta(\sqrt{n / \log n})$ errors and dense enough that the dual code has no low-weight codewords vulnerable to LDPC structural attacks.

## Depends on

- [Binary syndrome decoding and Goppa code indistinguishability](../../public-key/lattice-and-code-based-cryptography/code-and-lattice-based-schemes/mceliece-and-information-set-decoding/syndrome-decoding-problem.md)

## Proof depends on

None.

## Sources

- R. Misoczki, J.-P. Tillich, N. Sendrier, and P. S. L. M. Barreto, "MDPC-McEliece: new McEliece variants from moderate density parity-check codes", in *IEEE ISIT 2013*, pp. 2069–2073, [doi:10.1109/ISIT.2013.6620590](https://doi.org/10.1109/ISIT.2013.6620590), Section II.
- J. Bolkema, H. Gluesing-Luerssen, C. A. Kelley, K. E. Lauter, B. Malmskog, and J. Rosenthal, "Variations of the McEliece cryptosystem", in *Algebraic Geometry for Coding Theory and Cryptography*, Association for Women in Mathematics Series 9, Springer, 2017, pp. 129–150, [doi:10.1007/978-3-319-63931-4_5](https://doi.org/10.1007/978-3-319-63931-4_5).
