# Weighted entropic uncertainty for operator matrices

Let $\mathcal H$ be a nonzero complex Hilbert space and let $N,M\ge 1$ be integers. Equip $\mathcal H^N$ and $\mathcal H^M$ with the Hilbert direct sum norms, denoted by $\|\cdot\|_2$. Let $T:\mathcal H^N\to\mathcal H^M$ be a bounded linear map of operator norm one with blocks $T_{jk}:\mathcal H\to\mathcal H$ for $1\le j\le M$ and $1\le k\le N$. Take positive weights $\alpha_1,\ldots,\alpha_N$ and $\beta_1,\ldots,\beta_M$, and a bounded operator $O$ on $\mathcal H$. Set

$$
A=\max_k\alpha_k,\qquad B=\max_j\beta_j,\qquad c_O=\max_{j,k}\alpha_k\beta_j\|T_{jk}O\|_{\mathrm{op}},
$$

where $\|\cdot\|_{\mathrm{op}}$ is the operator norm on $\mathcal H$. For a unit vector $v=(v_i)_{i=1}^r$ in $\mathcal H^r$ and positive weights $w=(w_i)_{i=1}^r$, define its pressure by

$$
p_w(v)=-\sum_{i=1}^r\|v_i\|^2\log\bigl(w_i^2\|v_i\|^2\bigr),
$$

using the natural logarithm and taking the summand to be zero if $v_i=0$. If $\vartheta\ge 0$, $\|\Psi\|_2=\|T\Psi\|_2=1$, and $\|O\Psi_k-\Psi_k\|\le\vartheta$ for every $1\le k\le N$, then $c_O+NAB\vartheta>0$ and

$$
p_\beta(T\Psi)+p_\alpha(\Psi)\ge -2\log\bigl(c_O+NAB\vartheta\bigr).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Nalini Anantharaman and Stéphane Nonnenmacher, "Half-delocalization of eigenfunctions for the Laplacian on an Anosov manifold", Annales de l'Institut Fourier 57 (2007), 2465–2523, doi:10.5802/aif.2340, §6.1, Theorem 6.3, pp. 2518–2520; pressure convention in equation (6.2).
