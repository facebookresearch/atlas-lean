# HiPPO-LegS scaled Legendre projection and state-space matrix

The HiPPO-LegS operator projects a continuous history $u|_{[0, t]}$ onto the first $N$ rescaled orthonormal Legendre polynomials under the uniform measure on $[0, t]$, defining an explicit lower-triangular matrix $A_{\mathrm{LegS}}$.

Let $N \ge 1$ be an integer, and for each $k \in \{0, \dots, N - 1\}$ let $P_k : [-1, 1] \to \mathbb{R}$ denote the $k$-th Legendre polynomial normalized by $P_k(1) = 1$ (so $\int_{-1}^1 P_k(s) P_m(s)\, ds = \frac{2}{2k + 1} \delta_{km}$).

For any time $t > 0$, define the scaled orthonormal basis on $[0, t]$ with respect to the uniform probability measure $\mu^{(t)}(ds) = \frac{1}{t} \mathbf{1}_{[0, t]}(s)\, ds$ by

$$
g_n^{(t)}(s) = \sqrt{2n + 1} \, P_n\!\left(\frac{2s}{t} - 1\right), \qquad s \in [0, t], \; n \in \{0, \dots, N - 1\}.
$$

Given a continuous input $u : [0, \infty) \to \mathbb{R}$ (as in Gu et al., Definition 1), the **HiPPO-LegS coefficient vector** $c(t) \in \mathbb{R}^N$ is its $L^2(\mu^{(t)})$-orthogonal projection:

$$
c_n(t) = \frac{1}{t} \int_{0}^{t} u(s) \, g_n^{(t)}(s) \, ds, \qquad n \in \{0, \dots, N - 1\}.
$$

The associated **HiPPO-LegS matrices** $A_{\mathrm{LegS}} \in \mathbb{R}^{N \times N}$ and $B_{\mathrm{LegS}} \in \mathbb{R}^N$ are defined for $0 \le n, k \le N - 1$ by

$$
(A_{\mathrm{LegS}})_{n, k} = -\begin{cases}
\sqrt{(2n + 1)(2k + 1)}, & \text{if } n > k, \\
n + 1, & \text{if } n = k, \\
0, & \text{if } n < k,
\end{cases}
\qquad (B_{\mathrm{LegS}})_n = \sqrt{2n + 1}.
$$

## Depends on

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)

## Proof depends on

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)

## Sources

- A. Gu, T. Dao, S. Ermon, A. Rudra, and C. Ré, *HiPPO: recurrent memory with optimal polynomial projections*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), Section 3 and Theorem 2. <https://proceedings.neurips.cc/paper/2020/hash/102f0bb6efb3a6128a3c750dd16729be-Abstract.html>
