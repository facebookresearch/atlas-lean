# Non-consensus equilibria of spherical self-attention are strict saddles for d >= 3

In dimension $d \ge 3$ and for every $\beta \ge 0$, every non-consensus equilibrium of identity-value spherical self-attention admits an unstable ascent direction, so almost every initialization collapses to a single cluster.

Let $d \ge 3$, $n \ge 2$, and $\beta \ge 0$. Consider the identity-value USA gradient ascent flow $\dot{x}_i = n \nabla_{x_i} E_\beta(x)$ on $(\mathbb{S}^{d-1})^n$ (where $E_\beta(x) = \frac{1}{2\beta n^2} \sum_{i,j=1}^n e^{\beta \langle x_i, x_j \rangle}$ for $\beta > 0$ and $E_0(x) = \frac{1}{2n^2} \sum_{i,j=1}^n \langle x_i, x_j \rangle$ for $\beta = 0$) and the normalized SA flow on $(\mathbb{S}^{d-1})^n$.

1. **Strict-saddle property.** Let $x^* = (x_1^*, \dots, x_n^*) \in (\mathbb{S}^{d-1})^n$ be a critical point of $E_\beta$ that is not a consensus configuration (there exist $i, j$ with $x_i^* \ne x_j^*$). Then the Riemannian Hessian $\operatorname{Hess} E_\beta(x^*)$ has at least one strictly positive eigenvalue; averaging the second variation over tangent perturbations aligned with directions $v \in \mathbb{S}^{d-1}$ yields a strictly positive contribution because $d - 2 \ge 1$.

2. **Almost-everywhere collapse.** Combining real-analytic Łojasiewicz convergence to critical points with the center-stable manifold theorem shows that for every $d \ge 3$ and $\beta \ge 0$, the set of initial configurations $x(0) \in (\mathbb{S}^{d-1})^n$ whose USA or SA trajectory does not converge to a single cluster $x_1 = \cdots = x_n$ has zero Riemannian volume on $(\mathbb{S}^{d-1})^n$.

## Depends on

- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)

## Proof depends on

- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 6, Theorem 6.1 and Proposition 6.2. <https://doi.org/10.1090/bull/1863>
