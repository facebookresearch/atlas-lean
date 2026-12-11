# Linear diagonal hyperbolic system and boundary dissipativity invariants ρ₁ and ρ∞

A linear diagonal 1D hyperbolic system with boundary feedback couples outgoing boundary traces to incoming traces through a coupling matrix $K$, whose diagonally scaled norm invariants $\rho_1(K)$ and $\rho_\infty(K)$ govern $L^2$/$H^2$ and $C^1$ boundary dissipativity.

Let $L > 0$, let $m, p \ge 0$ with $n = m + p \ge 1$, and let $\Lambda_+(x) = \operatorname{diag}(\lambda_1(x), \dots, \lambda_m(x))$ and $\Lambda_-(x) = \operatorname{diag}(\mu_1(x), \dots, \mu_p(x))$ be $C^1$ positive diagonal matrices on $[0, L]$ bounded below by $\lambda_{\min} > 0$. Let $M \in C^1([0, L]; \mathbb{R}^{n \times n})$ and let $K \in \mathbb{R}^{n \times n}$ be a constant **boundary coupling matrix**. The **linear diagonal hyperbolic system with boundary feedback** for $\xi = (\xi_+, \xi_-) : [0, L] \times [0, T] \to \mathbb{R}^m \times \mathbb{R}^p$ is defined by

$$
\partial_t \begin{pmatrix} \xi_+ \\ \xi_- \end{pmatrix} + \begin{pmatrix} \Lambda_+(x) & 0 \\ 0 & -\Lambda_-(x) \end{pmatrix} \partial_x \begin{pmatrix} \xi_+ \\ \xi_- \end{pmatrix} = M(x) \begin{pmatrix} \xi_+ \\ \xi_- \end{pmatrix},
$$

subject to the linear boundary condition coupling incoming traces to outgoing traces:

$$
\begin{pmatrix} \xi_+(0, t) \\ \xi_-(L, t) \end{pmatrix} = K \begin{pmatrix} \xi_+(L, t) \\ \xi_-(0, t) \end{pmatrix}.
$$

Let $\mathcal{D}_{n,+}$ denote the set of $n \times n$ diagonal matrices with strictly positive diagonal entries, and let $|K|$ denote the entrywise absolute-value matrix $(|K_{ij}|)$. The **dissipative boundary invariants** of $K$ are

$$
\rho_1(K) = \inf_{D \in \mathcal{D}_{n,+}} \|D\, K\, D^{-1}\|_2, \qquad \rho_\infty(K) = \inf_{D \in \mathcal{D}_{n,+}} \|D\, K\, D^{-1}\|_\infty = \rho(|K|),
$$

where $\|\cdot\|_2$ is the Euclidean spectral norm, $\|\cdot\|_\infty$ is the maximum absolute row-sum norm, and $\rho(|K|)$ is the spectral radius of $|K|$. One always has $\rho(K) \le \rho_1(K) \le \rho_\infty(K) = \rho(|K|)$.

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Proof depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Sources

- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 2, Section 2.1 and Chapter 3, Section 3.1.
- [J.-M. Coron and G. Bastin, Dissipative boundary conditions for one-dimensional quasi-linear hyperbolic systems: Lyapunov stability for the $C^1$-norm, *SIAM J. Control Optim.* 53 (2015), 1464–1483](https://doi.org/10.1137/14097080X), Section 1.
