# Uniform perturbation bound for the ReLU Gram matrix

Let $d,n,m$ be positive integers and $x_1,\ldots,x_n$ unit vectors in $\mathbb R^d$. For $W=(w_1,\ldots,w_m)\in(\mathbb R^d)^m$, define the $n\times n$ matrix $H(W)$ by

$$
H(W)_{ij}=\frac{\langle x_i,x_j\rangle}{m}\sum_{k=1}^m\mathbf 1\{\langle w_k,x_i\rangle\ge 0,\ \langle w_k,x_j\rangle\ge 0\},\qquad 1\le i,j\le n,
$$

where $\mathbf 1$ denotes the indicator. Draw $W^0=(w^0_1,\ldots,w^0_m)$ with independent standard Gaussian components $w_k^0\sim\mathcal N(0,I_d)$. For every radius $R>0$ and $0<\eta<1$, with probability at least $1-\eta$ over $W^0$, the following holds simultaneously for every $W$ with $\|w_k-w_k^0\|_2\le R$ for all $1\le k\le m$:

$$
\|H(W)-H(W^0)\|_{\mathrm{op}}\le \frac{4n^2R}{\sqrt{2\pi}\,\eta}.
$$

Here $\|\cdot\|_2$ is the Euclidean norm and $\|\cdot\|_{\mathrm{op}}$ is its induced matrix norm.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. S. Du, X. Zhai, B. Póczos, and A. Singh, "Gradient descent provably optimizes over-parameterized neural networks", ICLR (2019), arXiv:1810.02054v2, Section 3.1, quantitative estimate in the proof of Lemma 3.2, p. 6.
