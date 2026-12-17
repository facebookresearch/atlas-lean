# Quadratic dual certificate for certifiable centrality

Let $d,k\ge 1$ be integers, $Z_1,\ldots,Z_k,x\in\mathbb{R}^d$, $r>0$, and $p\in[0,1]$. If $x$ is certifiably $(r,p)$-central with respect to $Z_1,\ldots,Z_k$, then there exist nonnegative real numbers $\alpha_i,\beta_i$ for $1\le i\le k$ and $\gamma$, and a polynomial $\sigma$ that is a finite sum of squares of affine linear polynomials in the real indeterminates $b=(b_1,\ldots,b_k)$ and $v=(v_1,\ldots,v_d)$, such that the following polynomial identity holds:

$$
pk-\sum_{i=1}^k b_i=\sum_{i=1}^k\alpha_i b_i\bigl(\langle Z_i-x,v\rangle-r\bigr)+\sum_{i=1}^k\beta_i(1-b_i^2)+\gamma(1-\|v\|_2^2)+\sigma(b,v).
$$

Here $\langle\cdot,\cdot\rangle$ and $\|\cdot\|_2$ are the Euclidean inner product and norm on $\mathbb{R}^d$.

## Depends on

- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)

## Proof depends on

None.

## Sources

- S. B. Hopkins, "Mean estimation with sub-Gaussian rates in polynomial time", The Annals of Statistics 48(2) (2020), 1193–1213, doi:10.1214/19-AOS1843, arXiv:1809.07425v4, Lemma 4.2, equation (4.1).
