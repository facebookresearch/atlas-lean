# Concentration of one ReLU Gram entry at initialization

Let $d,n,m$ be positive integers, let $x_1,\ldots,x_n$ be unit vectors in $\mathbb R^d$, and sample $w_1,\ldots,w_m$ independently from the standard Gaussian distribution $\mathcal N(0,I_d)$. For fixed $i,j\in\{1,\ldots,n\}$, let

$$
H_{ij}=\frac{\langle x_i,x_j\rangle}{m}\sum_{k=1}^m\mathbf 1\{\langle w_k,x_i\rangle\ge 0,\ \langle w_k,x_j\rangle\ge 0\},\qquad H^\infty_{ij}=\mathbb E[H_{ij}],
$$

where $\mathbf 1$ is the indicator of the stated conditions. For every $0<\eta\le 1/2$, with probability at least $1-\eta$ over the Gaussian weights,

$$
|H_{ij}-H^\infty_{ij}|\le \sqrt{\frac{2\log(1/\eta)}{m}}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- S. S. Du, X. Zhai, B. Póczos, and A. Singh, "Gradient descent provably optimizes over-parameterized neural networks", ICLR (2019), arXiv:1810.02054v2, Appendix A, fixed-entry estimate in the proof of Lemma 3.1, p. 15.
