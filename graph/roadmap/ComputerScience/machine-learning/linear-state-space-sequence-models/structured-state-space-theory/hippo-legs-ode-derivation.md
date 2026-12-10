# Exact ODE for HiPPO-LegS optimal Legendre memory

For any continuous input $u : [0, \infty) \to \mathbb{R}$, the HiPPO-LegS Legendre projection coefficients $c(t)$ satisfy the exact linear ODE $t \dot{c}(t) = A_{\mathrm{LegS}} c(t) + B_{\mathrm{LegS}} u(t)$ for all $t > 0$.

Let $N \ge 1$, let $u : [0, \infty) \to \mathbb{R}$ be continuous, and let $c(t) \in \mathbb{R}^N$ be the HiPPO-LegS projection vector of $u|_{[0, t]}$ onto the first $N$ rescaled orthonormal Legendre polynomials on $[0, t]$.

Then $c$ is continuously differentiable on $(0, \infty)$ and satisfies the exact linear ordinary differential equation

$$
t \, \frac{d}{dt} c(t) = A_{\mathrm{LegS}} \, c(t) + B_{\mathrm{LegS}} \, u(t) \qquad \text{for all } t > 0,
$$

where $A_{\mathrm{LegS}}$ and $B_{\mathrm{LegS}}$ are the HiPPO-LegS state and input matrices.

The proof differentiates $c_n(t) = t^{-1}\sqrt{2n+1} \int_0^t u(s) P_n(2s/t - 1)\, ds$ via Leibniz's integral rule (using $P_n(1) = 1$ for the boundary term $\frac{\sqrt{2n+1}}{t} u(t)$) and substitutes the classical Legendre derivative identity

$$
(x + 1) P_n'(x) = n P_n(x) + \sum_{k=0}^{n-1} (2k + 1) P_k(x)
$$

at $x = 2s/t - 1$, yielding the exact lower-triangular coefficients $-(n + 1)$ on the diagonal and $-\sqrt{(2n + 1)(2k + 1)}$ strictly below the diagonal.

## Depends on

- [HiPPO-LegS scaled Legendre projection and state-space matrix](hippo-legs-measure-and-operator.md)

## Proof depends on

- [HiPPO-LegS scaled Legendre projection and state-space matrix](hippo-legs-measure-and-operator.md)

## Sources

- A. Gu, T. Dao, S. Ermon, A. Rudra, and C. Ré, *HiPPO: recurrent memory with optimal polynomial projections*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), Theorem 2 and Appendix D.3. <https://proceedings.neurips.cc/paper/2020/hash/102f0bb6efb3a6128a3c750dd16729be-Abstract.html>
