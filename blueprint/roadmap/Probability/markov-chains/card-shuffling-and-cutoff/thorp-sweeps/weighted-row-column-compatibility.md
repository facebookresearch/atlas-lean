# Weighted compatibility on balanced rectangles

There exist real $L,C_0>0$ and $m_0>1$ with the following property. Take $n=2^d$ for a natural $d$ and natural $A,D$ with $AD=n$ (so $A$ and $D$ are powers of two), and set $m=\sqrt n$ and $\theta=1-L/\log m$. Assume $m\ge m_0$, $\theta>0$, and $m/2\le A,D\le2m$. Give each row a permutation $r_i$ of the $D$ columns, each column a permutation $c_k$ of the $A$ rows, and nonnegative weights $w_i,v_k$ respectively on these finite groups. Call the pair compatible if for every original column $j$ the map $i\mapsto c_{r_i(j)}(i)$ is injective. Under independent uniform row and column permutations,

$$
\frac{(AD)!}{(D!)^A(A!)^D}\,\mathbb E\left[\mathbf 1_{\rm compatible}\prod_i w_i(r_i)\prod_k v_k(c_k)\right]
\le e^{C_0 n^{54/100}}\prod_i(\mathbb E w_i^{1/\theta})^\theta\prod_k(\mathbb E v_k^{1/\theta})^\theta.
$$

The expectations on the right are the separate uniform group means.

**Conventions.** Use row and column permutation choices, the injectivity test in the original columns, and the exact factorial normalization and power means.

## Expansion

Statement prerequisites:

The statement uses the explicit definitions given above.

## Sources

- OpenAI, *Compatibility entropy and the spectrum of a Thorp sweep*, preprint, September 26, 2026, openai/math at commit 3344da59991ed94f9ba711217b29c1d760badfa6, [paper.pdf](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Compatibility-entropy-and-the-spectrum-of-a-Thorp-sweep-September-26-2026/paper.pdf): Section 1, Theorem 1.1 and equation (1), in the setting $n=2^d$ of Section 1.
