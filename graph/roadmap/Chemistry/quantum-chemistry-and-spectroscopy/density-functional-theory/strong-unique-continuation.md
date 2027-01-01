# Strong unique continuation

Let $n\ge1$ be an integer and write $B_R=\{x\in\mathbb R^n:|x|<R\}$.

For every $\delta$ with $0<\delta<3/4$ there is a constant $\varepsilon_{\delta,n}>0$, depending only on $\delta$ and $n$, such that the following holds. Let $V\in L^2_{\mathrm{loc}}(\mathbb R^n)$, and assume that for every $R>0$ there is a constant $c_R\ge0$ such that, for every $u\in H^2(\mathbb R^n)$,

$$
\int_{B_R}|V(x)|^2|u(x)|^2\,dx
\le\varepsilon_{\delta,n}\int_{\mathbb R^n}\left|(-\Delta)^{3/4-\delta}u(x)\right|^2\,dx
+c_R\int_{\mathbb R^n}|u(x)|^2\,dx.
$$

Let $\Psi\in H^2_{\mathrm{loc}}(\mathbb R^n)$ solve

$$
-\Delta\Psi+V\Psi=0.
$$

If $\Psi$ vanishes on a set of positive Lebesgue measure, or [vanishes to infinite order](vanishing-to-infinite-order.md) at a point of $\mathbb R^n$, then $\Psi=0$ almost everywhere.

## Depends on

- [Vanishing to infinite order](vanishing-to-infinite-order.md)

## Proof depends on

None.

## Expansion

- Prove that for every $\xi$ with $0<\xi<1$ there are constants $\kappa_{\xi,n}$ and $\tau_0\ge1$ such that for every $s\in[0,1]$, every $\tau\ge\tau_0$ and every $u\in C^\infty_c(B_{1/2}\setminus\{0\};\mathbb C)$,

$$
\tau^{\frac32-2s}\left\|(-\Delta)^{(1-\xi)s}\left(e^{\tau\phi}u\right)\right\|_{L^2(\mathbb R^n)}\le\kappa_{\xi,n}\left\|e^{\tau\phi}\Delta u\right\|_{L^2(B_1)},
$$

  where $\phi(x)=-\ln|x|+(-\ln|x|)^{-1/2}$ (Garrigue, arXiv:1804.07564v7, §2, Step 3).

## Sources

- Louis Garrigue, *Unique continuation for many-body Schrödinger operators and the Hohenberg-Kohn theorem*, Math. Phys. Anal. Geom. 21 (2018), article 27, §1.1, Theorem 1.1, and §2. Author's revised version: [arXiv:1804.07564v7](https://arxiv.org/abs/1804.07564v7), §1.1, Theorem 1.1, and §2, Step 3 and its correction footnote.
- Louis Garrigue, *Unique continuation for many-body Schrödinger operators and the Hohenberg-Kohn theorem. II. The Pauli Hamiltonian*, Doc. Math. 25 (2020), 869–898, Corollary 2.2 and footnote 1. [doi:10.4171/dm/765](https://doi.org/10.4171/dm/765).
