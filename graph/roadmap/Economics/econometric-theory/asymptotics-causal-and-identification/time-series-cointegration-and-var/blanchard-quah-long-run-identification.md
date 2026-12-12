# Blanchard-Quah identification by long-run restrictions

In a bivariate VAR for output growth and unemployment with orthonormal shocks, requiring one shock to have no long-run effect on output makes the long-run impact matrix lower triangular, so the structural representation is identified up to sign from the reduced form.

**Setting.** Let $y_t=(\Delta x_t,U_t)^\top$ follow a stable VAR $y_t=\sum_{j=1}^pB_jy_{t-j}+u_t$ with $\Sigma_u$ positive definite and $B(1)=I_2-\sum_jB_j$ nonsingular. Structural shocks $e_t$ satisfy $u_t=Ce_t$ with $C$ invertible, $E[e_te_t^\top]=I_2$, so $CC^\top=\Sigma_u$. The long-run effect of $e_t$ on $y$ is

$$
L=B(1)^{-1}C,
$$

and its first row gives the long-run effect on the level $x_t$.

**Theorem (Blanchard and Quah 1989).** Impose that the second shock has no long-run effect on $x_t$, that is $L_{12}=0$, and normalize $L_{11}>0$ and $L_{22}>0$. Then $L$ is the unique lower-triangular matrix with positive diagonal satisfying

$$
LL^\top=B(1)^{-1}\Sigma_u(B(1)^{-1})^\top,
$$

namely its Cholesky factor, and $C=B(1)L$ is uniquely determined. Hence the structural moving-average representation is identified from the reduced form, unique up to the signs fixed by the normalization.

## Depends on

- [Structural vector autoregression and identifying restrictions](structural-var-model.md)

## Proof depends on

None.

## Sources

- O. J. Blanchard and D. Quah (1989), The dynamic effects of aggregate demand and supply disturbances, American Economic Review 79(4), 655-673.
- NBER working-paper version: [The Dynamic Effects of Aggregate Demand and Supply Disturbances](https://doi.org/10.3386/w2737) (1988).
