# Hidden-weight displacement under a ReLU Gram spectral gap

Let $d,n,m$ be positive integers and $T>0$. For $1\le i\le n$, let $x_i\in\mathbb R^d$ be a unit vector and $y_i\in\mathbb R$ its fixed label. For $1\le k\le m$, let $a_k\in\{-1,1\}$ be fixed and let $w_k:[0,T]\to\mathbb R^d$ be absolutely continuous. Write $b_{ik}(s)=\mathbf 1\{\langle w_k(s),x_i\rangle\ge 0\}$, with the indicator equal to one at a zero inner product. Define the residuals and the Gram matrix by

$$
r_i(s)=\frac{1}{\sqrt m}\sum_{k=1}^m a_k\max\{0,\langle w_k(s),x_i\rangle\}-y_i,\qquad H_{ij}(s)=\frac{\langle x_i,x_j\rangle}{m}\sum_{k=1}^m b_{ik}(s)b_{jk}(s)\quad(1\le i,j\le n).
$$

Suppose that for almost every $s\in[0,T]$, the smallest eigenvalue of $H(s)$ is at least $\lambda/2$ for a constant $\lambda>0$, and the hidden weights satisfy

$$
w_k'(s)=-\frac{a_k}{\sqrt m}\sum_{i=1}^n r_i(s)x_i b_{ik}(s)\qquad(1\le k\le m).
$$

Then, writing $r(s)=(r_i(s))_{i=1}^n$ and using Euclidean norms, for all $t\in[0,T]$ and $1\le k\le m$,

$$
\|w_k(t)-w_k(0)\|_2\le \sqrt{\frac{n}{m}}\,\|r(0)\|_2\int_0^t e^{-\lambda s/2}\,ds\le \frac{2\sqrt{n/m}}{\lambda}\,\|r(0)\|_2.
$$

## Depends on

None.

## Proof depends on

- [Gradient-flow identity for the neural tangent kernel](../gradient-flow-identity.md)
- [Residual decay under a uniform spectral gap](ntk-residual-decay-under-gap.md)

## Sources

- S. S. Du, X. Zhai, B. Póczos, and A. Singh, "Gradient descent provably optimizes over-parameterized neural networks", ICLR (2019), arXiv:1810.02054v2, equation (4), p. 2, and Section 3.1, speed-and-integration argument in the proof of Lemma 3.3, pp. 6–7.
