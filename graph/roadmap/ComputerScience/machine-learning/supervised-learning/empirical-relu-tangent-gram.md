# Empirical tangent Gram matrix for a two-layer ReLU network

Let $d,m,n$ be positive integers, let $x_1,\ldots,x_n\in\mathbb R^d$ be inputs, and let $W=(w_1,\ldots,w_m)$ be first-layer weights in $(\mathbb R^d)^m$. Use the bias-free network $f_W(x)=m^{-1/2}\sum_{r=1}^m a_r\sigma(\langle w_r,x\rangle)$ with fixed $a_r\in\{-1,1\}$, $\sigma(z)=\max\{0,z\}$, and the Euclidean inner product. With the ReLU slope at zero chosen to be $1$, the first-layer parameter feature for input $i$ and unit $r$ is $g_{ir}(W)=m^{-1/2}a_rx_i\mathbf{1}_{\{\langle w_r,x_i\rangle\ge 0\}}$ for $1\le i\le n$ and $1\le r\le m$. Here an indicator is $1$ when its condition holds and $0$ otherwise. The empirical tangent Gram matrix $H(W)\in\mathbb R^{n\times n}$ has entries, for $1\le i,j\le n$,

$$
H(W)_{ij}=\sum_{r=1}^m\langle g_{ir}(W),g_{jr}(W)\rangle
=\frac{\langle x_i,x_j\rangle}{m}\sum_{r=1}^m\mathbf{1}_{\{\langle w_r,x_i\rangle\ge 0,\ \langle w_r,x_j\rangle\ge 0\}}.
$$

## Depends on

- [Two-layer ReLU network](two-layer-neural-networks-and-barron-space/two-layer-re-lu.md)

## Proof depends on

None.

## Sources

- Simon S. Du, Xiyu Zhai, Barnabás Póczos, and Aarti Singh, "Gradient Descent Provably Optimizes Over-parameterized Neural Networks," ICLR (2019), arXiv:1810.02054v2, Section 1, Equations (1) and (4) and footnote 2, p. 2; Section 3.1, Equations (5)–(6), p. 5.
