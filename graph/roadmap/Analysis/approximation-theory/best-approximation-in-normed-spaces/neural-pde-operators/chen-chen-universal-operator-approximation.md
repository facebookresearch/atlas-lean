# Chen–Chen universal approximation theorem for nonlinear operators

Every continuous nonlinear operator $G : V \to C(K_2)$ from a compact subset $V \subset C(K_1)$ can be approximated uniformly to any accuracy $\varepsilon > 0$ by a finite sum of products of shallow branch networks acting on sensor evaluations $u(x_1), \dots, u(x_m)$ and shallow trunk networks acting on output coordinates $y \in K_2$.

Let $K_1 \subset \mathbb{R}^{d_1}$ and $K_2 \subset \mathbb{R}^{d_2}$ be compact sets, let $V \subset C(K_1)$ be a compact subset of continuous real-valued functions (equipped with the supremum norm), and let $G : V \to C(K_2)$ be a continuous nonlinear operator. Let $\sigma : \mathbb{R} \to \mathbb{R}$ be a continuous non-polynomial tempered distribution ($\sigma \in C(\mathbb{R}) \cap \mathcal{S}'(\mathbb{R})$, which Chen–Chen 1995 Theorem 1 proves is Tauber–Wiener; by Leshno–Lin–Pinkus–Schocken 1993, any continuous non-polynomial $\sigma \in C(\mathbb{R})$ suffices for the underlying finite-dimensional shallow-network density).

Then for every $\varepsilon > 0$, there exist positive integers $m, p, M$, sensor points $x_1, \dots, x_m \in K_1$, real parameters $c_i^k, \xi_{ij}^k, \theta_i^k, \zeta_k \in \mathbb{R}$, and vectors $w_k \in \mathbb{R}^{d_2}$ ($1 \le k \le p$, $1 \le i \le M$, $1 \le j \le m$) such that the two-layer branch–trunk operator

$$
\widetilde{G}(u)(y) = \sum_{k=1}^{p} \underbrace{\left(\sum_{i=1}^{M} c_i^k \,\sigma\!\left(\sum_{j=1}^{m} \xi_{ij}^k u(x_j) + \theta_i^k\right)\right)}_{\text{branch } b_k(u)} \underbrace{\sigma\bigl(w_k \cdot y + \zeta_k\bigr)}_{\text{trunk } t_k(y)}
$$

approximates $G$ uniformly over $V \times K_2$:

$$
\sup_{u \in V} \sup_{y \in K_2} \bigl| G(u)(y) - \widetilde{G}(u)(y) \bigr| < \varepsilon.
$$

## Depends on

- [Nonlinear operator learning in Banach spaces](nonlinear-operator-learning-in-banach-spaces.md)
- [Universal approximation](../../universal-approximation.md)

## Proof depends on

- [Nonlinear operator learning in Banach spaces](nonlinear-operator-learning-in-banach-spaces.md)
- [Universal approximation](../../universal-approximation.md)

## Sources

- [T. Chen and H. Chen, *Universal approximation to nonlinear operators by neural networks with arbitrary activation functions and its application to dynamical systems*, IEEE Trans. Neural Netw. 6(4) (1995), 911–917](https://doi.org/10.1109/72.392253), Theorems 1 and 5.
- [M. Leshno, V. Ya. Lin, A. Pinkus and S. Schocken, *Multilayer feedforward networks with a nonpolynomial activation function can approximate any function*, Neural Networks 6(6) (1993), 861–867](https://doi.org/10.1016/s0893-6080(05)80131-5), Theorem 1.
