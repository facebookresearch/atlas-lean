# Equivalence of $L_{-1} Z = 0$ and $L_0 Z = 0$ with the string and dilaton equations

For Witten's partition function $Z_{\mathrm{WK}} = \exp(F)$, the first two Virasoro constraints $L_{-1} Z_{\mathrm{WK}} = 0$ and $L_0 Z_{\mathrm{WK}} = 0$ are equivalent respectively to the string equation (with $\langle \tau_0^3 \rangle_0 = 1$) and the dilaton equation (with $\langle \tau_1 \rangle_1 = 1/24$).

Because $L_{-1}$ and $L_0$ are first-order linear differential operators plus a scalar multiplication term, $L_m e^F = 0$ is equivalent to $L_m F = 0$ for $m \in \{-1, 0\}$:

1. **String constraint ($m = -1$)**: $L_{-1} Z_{\mathrm{WK}} = 0$ reads

$$\frac{\partial F}{\partial t_0} = \frac{t_0^2}{2\hbar^2} + \sum_{k \ge 0} t_{k+1} \frac{\partial F}{\partial t_k}.$$

Equating coefficients of $\hbar^{2g-2} t_{d_1} \cdots t_{d_n}$ gives $\langle \tau_0^3 \rangle_0 = 1$ at $(g, n) = (0, 2)$ ($t_0^2/2$) and the string equation $\langle \tau_0 \tau_{d_1} \cdots \tau_{d_n} \rangle_g = \sum_{i: d_i > 0} \langle \tau_{d_1} \cdots \tau_{d_i - 1} \cdots \tau_{d_n} \rangle_g$ for all $2g - 2 + n > 0$.

2. **Dilaton constraint ($m = 0$)**: $L_0 Z_{\mathrm{WK}} = 0$ reads

$$\frac{\partial F}{\partial t_1} = \frac{1}{24} + \sum_{k \ge 0} \frac{2k + 1}{3} t_k \frac{\partial F}{\partial t_k}.$$

Using the dimension constraint $\sum_{i=1}^n d_i = 3g - 3 + n$ so $\sum_{i=1}^n (2d_i + 1) = 6g - 6 + 3n = 3(2g - 2 + n)$, equating coefficients gives $\langle \tau_1 \rangle_1 = \frac{1}{24}$ at the constant term ($g = 1, n = 0$) and the dilaton equation $\langle \tau_1 \tau_{d_1} \cdots \tau_{d_n} \rangle_g = (2g - 2 + n) \langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$ for all $2g - 2 + n > 0$.

## Depends on

- [Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series](virasoro-operators-for-witten-kontsevich.md)
- [The string equation for $\psi$-class intersection numbers](../tautological-ring/string-equation-for-psi-classes.md)
- [The dilaton equation for $\psi$-class intersection numbers](../tautological-ring/dilaton-equation-for-psi-classes.md)
- [Genus-$1$ evaluation $\langle \tau_1 \rangle_1 = 1/24$ and the generic $\mathbb{Z}/2$ stabilizer](genus-one-one-point-evaluation.md)

## Proof depends on

- [Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series](virasoro-operators-for-witten-kontsevich.md)
- [The string equation for $\psi$-class intersection numbers](../tautological-ring/string-equation-for-psi-classes.md)
- [The dilaton equation for $\psi$-class intersection numbers](../tautological-ring/dilaton-equation-for-psi-classes.md)
- [Genus-$1$ evaluation $\langle \tau_1 \rangle_1 = 1/24$ and the generic $\mathbb{Z}/2$ stabilizer](genus-one-one-point-evaluation.md)

## Sources

- R. Dijkgraaf, H. Verlinde, and E. Verlinde, *Loop equations and Virasoro constraints in non-perturbative two-dimensional quantum gravity*, Nuclear Phys. B 348 (1991), §2, pp. 440–443, [https://doi.org/10.1016/0550-3213(91)90199-8](https://doi.org/10.1016/0550-3213(91)90199-8).
- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, pp. 251–253, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
