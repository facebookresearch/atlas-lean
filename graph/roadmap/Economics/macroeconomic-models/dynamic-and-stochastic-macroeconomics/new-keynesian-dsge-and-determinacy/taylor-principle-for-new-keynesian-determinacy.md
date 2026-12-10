# Taylor principle for determinacy in the New Keynesian model

In the canonical three-equation New Keynesian model with nonnegative policy weights $\phi_\pi, \phi_x \ge 0$, the rational expectations equilibrium is locally determinate if and only if the Taylor-principle inequality $\kappa(\phi_\pi - 1) + (1 - \beta)\phi_x > 0$ holds.

Consider the [canonical three-equation New Keynesian DSGE system](dynamic-is-curve-and-three-equation-nk-model.md) with $\beta \in (0, 1)$, $\sigma > 0$, $\kappa > 0$, and policy coefficients $\phi_\pi \ge 0$, $\phi_x \ge 0$. Because both $x_t$ and $\pi_t$ are non-predetermined ($n_1 = 0, n_2 = 2$), the [Blanchard–Kahn theorem](blanchard-kahn-determinacy-theorem.md) requires both eigenvalues of $A$ to lie strictly outside the unit circle (equivalently, both eigenvalues of $M = A^{-1}$ inside the unit circle).

**Theorem (Bullard–Mitra 2002; Woodford 2003).** For $\phi_\pi \ge 0$ and $\phi_x \ge 0$, both eigenvalues of $A$ have modulus strictly greater than $1$ (giving a unique non-explosive rational expectations equilibrium) if and only if

$$
\kappa (\phi_\pi - 1) + (1 - \beta) \phi_x > 0,
$$

equivalently $\phi_\pi + \frac{1 - \beta}{\kappa} \phi_x > 1$. When the reverse strict inequality holds, exactly one eigenvalue of $A$ lies inside the unit circle and the model exhibits indeterminacy.

**Proof sketch.** Invert $A$ explicitly: with $D = 1 + \sigma^{-1}(\phi_x + \kappa \phi_\pi) > 0$, the inverse $M = A^{-1}$ has determinant $a_0 = \beta / D > 0$ and trace

$$
a_1 = \operatorname{tr}(M) = \frac{1 + \beta + \sigma^{-1}(\kappa + \beta \phi_x)}{D} > 0.
$$

By the Schur–Cohn / Jury criterion for $2 \times 2$ matrices with positive $a_0, a_1$, both roots of $\mu^2 - a_1 \mu + a_0 = 0$ satisfy $|\mu| < 1$ iff $a_0 < 1$ and $1 - a_1 + a_0 > 0$. Since $\beta < 1 \le D$, $a_0 < 1$ holds automatically, and multiplying $1 - a_1 + a_0 > 0$ by $\sigma D > 0$ yields $\kappa(\phi_\pi - 1) + (1 - \beta)\phi_x > 0$.

## Depends on

- [Canonical three-equation New Keynesian DSGE system](dynamic-is-curve-and-three-equation-nk-model.md)
- [Blanchard–Kahn determinacy theorem](blanchard-kahn-determinacy-theorem.md)

## Proof depends on

- [Canonical three-equation New Keynesian DSGE system](dynamic-is-curve-and-three-equation-nk-model.md)
- [Blanchard–Kahn determinacy theorem](blanchard-kahn-determinacy-theorem.md)

## Sources

- James Bullard and Kaushik Mitra, "Learning about monetary policy rules", *Journal of Monetary Economics* 49(6):1105–1129, 2002, [doi:10.1016/S0304-3932(02)00144-7](https://doi.org/10.1016/S0304-3932(02)00144-7), Proposition 1 (p. 1111).
- Michael Woodford, *Interest and Prices: Foundations of a Theory of Monetary Policy*, Princeton University Press, 2003, [doi:10.2307/j.ctv30pnvmf](https://doi.org/10.2307/j.ctv30pnvmf), Chapter 4, Proposition 4.3 (pp. 253–255).
