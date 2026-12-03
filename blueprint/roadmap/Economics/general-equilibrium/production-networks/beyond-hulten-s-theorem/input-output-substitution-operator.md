# Input-output substitution operator

In a production economy with input-output matrix $\Omega$ and Leontief inverse $\Psi$ (as in a [nested-CES economy in standard form](nested-ces-economy-in-standard-form.md), but with arbitrary constant-returns production functions), let producer $k$ have a twice differentiable unit cost function $C_k$ of input prices. The *Allen–Uzawa elasticity of substitution* between inputs $x$ and $y$ is

$$\theta_k(x, y) = \frac{C_k\, \partial_x \partial_y C_k}{\partial_x C_k\, \partial_y C_k},$$

and it is symmetric in $x, y$.

The *input-output substitution operator* of producer $k$ maps two vectors $u, v$ indexed by producers and factors to

$$\Phi_k(u, v) = \sum_{x \ne y} \Omega_{kx}\, \Omega_{ky}\, \bigl(\theta_k(x, y) - 1\bigr)\, u_x\, v_y.$$

The source also writes it as

$$\frac12 E_{\Omega^{(k)}}\bigl((\theta_k(x,y) - 1)(u_x - u_y)(v_x - v_y)\bigr).$$

When producer $k$ has a CES technology with elasticity $\theta_k$, it states that $\Phi_k(u, v) = (\theta_k - 1)\operatorname{Cov}_{\Omega^{(k)}}(u, v)$.

## Depends on

- [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 5 (beyond CES), equations (18)–(19). Locators are to NBER Working Paper 23145, revised September 2018, pp. 35–36.
