# Yang Spontaneous Magnetization of the 2D Ising Model

The square-lattice nearest-neighbour Ising ferromagnet has spontaneous magnetization $(1 - \sinh^{-4} 2K)^{1/8}$ below the critical temperature and zero above it, so the magnetization critical exponent is $\beta = 1/8$.

Consider the Ising model on $\mathbb{Z}^2$ with energy $-J \sum_{\langle x y \rangle} \sigma_x \sigma_y$ over nearest-neighbour pairs, $J > 0$, zero external field, and inverse temperature $\beta_{\mathrm{inv}} > 0$; put $K = \beta_{\mathrm{inv}} J$ and $K_c = \tfrac12 \log(1 + \sqrt{2})$, so that $\sinh 2K_c = 1$. Let $M_0(K) = \lim_{L \to \infty} \langle \sigma_0 \rangle^{+}_{\Lambda_L, K}$ be the spontaneous magnetization, the limit of the expectation of $\sigma_0$ in the boxes $\Lambda_L = \{-L, \dots, L\}^2$ with plus boundary condition. Then

$$
M_0(K) = \begin{cases} \big( 1 - \sinh^{-4}(2K) \big)^{1/8}, & K > K_c, \\ 0, & 0 \le K \le K_c . \end{cases}
$$

In particular

$$
M_0(K) = \big( 8\sqrt{2} \, (K - K_c) \big)^{1/8} \, (1 + o(1)) \qquad (K \downarrow K_c),
$$

so $\lim_{K \downarrow K_c} \log M_0(K) / \log(K - K_c) = 1/8$.

## Context

Yang's formula was the first exact computation of an order parameter at a genuine phase transition, and its exponent $1/8$, far from the mean-field value $1/2$, showed that classical theories of criticality fail in two dimensions. It anchors the exact solution of the two-dimensional Ising universality class used throughout the theory of adsorbed monolayers and binary alloys.

## Depends on

None.

## Proof depends on

None.

## Expansion

The plus-state magnetization squared equals the long-distance limit of the two-point function, $M_0^2 = \lim_{n \to \infty} \langle \sigma_0 \sigma_{n e_1} \rangle$, by GKS monotonicity and the identification of the plus state with the field-limit state. The two-point function along a row is a Toeplitz determinant obtained from the free-fermion (Pfaffian) solution of the model, and Szego's strong limit theorem evaluates its limit, giving $M_0^8 = 1 - \sinh^{-4}(2K)$ for $K > K_c$; Yang's original route computed the same quantity as an off-diagonal limit of the transfer matrix. For $K < K_c$ the Toeplitz symbol has nonzero winding number and the determinants tend to zero, and at $K = K_c$ vanishing follows from the power-law decay of the critical two-point function. The asymptotic form follows from the derivative $8 \cosh(2K_c) / \sinh^5(2K_c) = 8\sqrt{2}$ of $1 - \sinh^{-4}(2K)$ at $K_c$. Prerequisites are the Pfaffian or transfer-matrix solution of the planar Ising model, Szego's strong limit theorem for Toeplitz determinants, and the identification of the plus-boundary magnetization with the square root of long-range order.

## Sources

- [C. N. Yang, The spontaneous magnetization of a two-dimensional Ising model, Phys. Rev. 85 (1952) 808-816](https://doi.org/10.1103/PhysRev.85.808)
