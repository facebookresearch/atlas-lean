# Fourier Neural Operator universal approximation theorem

For any continuous nonlinear operator $\mathcal{G}^\dagger$ from $H^s(\mathbb{T}^d; \mathbb{R}^{d_a})$ to $H^{s'}(\mathbb{T}^d; \mathbb{R}^{d_u})$ ($s, s' \ge 0$) and any compact subset $K \subset H^s$, there exists a Fourier Neural Operator $\mathcal{N}$ approximating $\mathcal{G}^\dagger$ to arbitrary accuracy $\varepsilon > 0$ uniformly on $K$ in the $H^{s'}$ norm.

Let $d, d_a, d_u \ge 1$, let $s, s' \ge 0$, let $\mathcal{G}^\dagger$ be a continuous nonlinear operator from $H^s(\mathbb{T}^d; \mathbb{R}^{d_a})$ to $H^{s'}(\mathbb{T}^d; \mathbb{R}^{d_u})$,  and let $K \subset H^s(\mathbb{T}^d; \mathbb{R}^{d_a})$ be a compact subset. Let $\sigma \in C^\infty(\mathbb{R})$ be a non-polynomial, globally Lipschitz activation function.

Then for every $\varepsilon > 0$, there exists a continuous Fourier Neural Operator $\mathcal{N}$ from $H^s(\mathbb{T}^d; \mathbb{R}^{d_a})$ to $H^{s'}(\mathbb{T}^d; \mathbb{R}^{d_u})$ such that

$$
\sup_{a \in K} \bigl\| \mathcal{G}^\dagger(a) - \mathcal{N}(a) \bigr\|_{H^{s'}(\mathbb{T}^d; \mathbb{R}^{d_u})} \le \varepsilon.
$$

Furthermore, for any bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$ (rescaled and translated so $\overline{\Omega} \subset (0, 2\pi)^d$), composing with a bounded linear periodic extension operator $E : H^s(\Omega) \to H^s(\mathbb{T}^d)$ and restriction to $\Omega$ extends universal approximation to continuous operators from $H^s(\Omega; \mathbb{R}^{d_a})$ to $H^{s'}(\Omega; \mathbb{R}^{d_u})$ (Kovachki–Lanthaler–Mishra 2021, Theorem 9). Analogous universal approximation holds for general integral-kernel neural operators on bounded Lipschitz domains (Kovachki et al. 2023, Theorem 11).

## Depends on

- [Fourier Neural Operator (FNO) architecture](fourier-neural-operator-architecture.md)
- [Universal approximation](../../universal-approximation.md)

## Proof depends on

- [Fourier Neural Operator (FNO) architecture](fourier-neural-operator-architecture.md)
- [Universal approximation](../../universal-approximation.md)

## Sources

- [N. Kovachki, S. Lanthaler and S. Mishra, *On Universal Approximation and Error Bounds for Fourier Neural Operators*, J. Mach. Learn. Res. 22(290) (2021), 1–76](https://jmlr.org/papers/v22/21-0806.html), Section 2.4, Theorems 5 and 9.
- [N. Kovachki, Z. Li, B. Liu, K. Azizzadenesheli, K. Bhattacharya, A. Stuart and A. Anandkumar, *Neural Operator: Learning Maps Between Function Spaces With Applications to PDEs*, J. Mach. Learn. Res. 24(89) (2023), 1–97](https://jmlr.org/papers/v24/21-1524.html), Section 9.3, Theorem 11.
