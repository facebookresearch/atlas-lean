# SAV-BDF1 unconditional modified energy stability

The semi-implicit first-order SAV-BDF1 discretization of a gradient flow is linear with constant-coefficient elliptic solves decoupled via the Sherman–Morrison formula and unconditionally decreases the modified discrete energy $\widetilde{E}(u^n, r^n)$ for every $\Delta t > 0$.

Under the hypotheses of the SAV reformulation (symmetric nonnegative linear operator $\mathcal{L}$, symmetric positive-definite mobility $\mathcal{G}$, and $E_1(u) + C_0 > 0$), set $b^n = E_1'(u^n) / \sqrt{E_1(u^n) + C_0}$. For any time step $\Delta t > 0$, the SAV-BDF1 scheme advances $(u^n, r^n)$ to $(u^{n+1}, r^{n+1})$ by solving the linear system

$$
\frac{u^{n+1} - u^n}{\Delta t} = -\mathcal{G} \mu^{n+1}, \qquad \mu^{n+1} = \mathcal{L} u^{n+1} + r^{n+1} b^n, \qquad r^{n+1} - r^n = \frac{1}{2} \bigl(b^n,\, u^{n+1} - u^n\bigr).
$$

**(1) Unique solvability via two constant-coefficient linear solves.** Eliminating $r^{n+1}$ yields

$$
\left(I + \Delta t \,\mathcal{G}\mathcal{L}\right) u^{n+1} + \frac{\Delta t}{2} \bigl(b^n, u^{n+1}\bigr)\,\mathcal{G} b^n = g^n,
$$

where

$$
g^n = u^n - \Delta t \Bigl(r^n - \frac{1}{2}(b^n, u^n)\Bigr) \mathcal{G} b^n.
$$

Because $(I + \Delta t \,\mathcal{G}\mathcal{L})^{-1} \mathcal{G}$ is symmetric positive definite, the scalar Sherman–Morrison denominator satisfies

$$
1 + \frac{\Delta t}{2} \Bigl(b^n,\, (I + \Delta t\,\mathcal{G}\mathcal{L})^{-1} \mathcal{G} b^n\Bigr) \ge 1 > 0,
$$

so $(u^{n+1}, r^{n+1})$ is uniquely determined by solving two linear systems with the fixed operator $I + \Delta t\,\mathcal{G}\mathcal{L}$.

**(2) Unconditional modified energy dissipation.** Taking the inner product of the three discrete equations with $\Delta t\,\mu^{n+1}$, $-(u^{n+1} - u^n)$, and $2 r^{n+1}$ respectively cancels the nonlinear coupling term $r^{n+1}(b^n, u^{n+1} - u^n)$ identically and yields, for every $\Delta t > 0$,

$$
\widetilde{E}(u^{n+1}, r^{n+1}) - \widetilde{E}(u^n, r^n) = -\frac{1}{2}\bigl(u^{n+1} - u^n,\, \mathcal{L}(u^{n+1} - u^n)\bigr) - (r^{n+1} - r^n)^2 - \Delta t\,(\mathcal{G}\mu^{n+1}, \mu^{n+1}) \le 0.
$$

## Depends on

- [Scalar Auxiliary Variable (SAV) reformulation of gradient flows](scalar-auxiliary-variable-sav-reformulation.md)
- [Theta-method for ordinary differential equations](../../euler-method/is-theta-method-run.md)

## Proof depends on

- [Scalar Auxiliary Variable (SAV) reformulation of gradient flows](scalar-auxiliary-variable-sav-reformulation.md)

## Sources

- [J. Shen, J. Xu and J. Yang, *The scalar auxiliary variable (SAV) approach for gradient flows*, J. Comput. Phys. 353 (2018), 407–416](https://doi.org/10.1016/j.jcp.2017.10.021), Section 3.
- [J. Shen, J. Xu and J. Yang, *A New Class of Efficient and Robust Energy Stable Schemes for Gradient Flows*, SIAM Review 61(3) (2019), 474–506](https://doi.org/10.1137/17m1150153), Section 2.1, scheme (2.4).
