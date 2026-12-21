# The Weierstrass $\wp$ function

Let $\omega_1,\omega_2\in\mathbb C$ be linearly independent over $\mathbb R$ and set $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$. For $z\in\mathbb C$, define

$$
\wp_\Lambda(z)=\sum_{\lambda\in\Lambda}
\left(\frac{1}{(z-\lambda)^2}-\frac{1}{\lambda^2}\right).
$$

The sum is unordered. Division by zero gives zero in each fraction, including the second fraction at $\lambda=0$ and the first at $\lambda=z$ when $z\in\Lambda$.

Source: Mathlib, [`PeriodPair.weierstrassP`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L266 "PeriodPair.weierstrassP").
