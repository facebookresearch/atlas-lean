# Structural vector autoregression and identifying restrictions

A structural vector autoregression writes a vector time series as driven by orthonormal structural shocks through an invertible impact matrix; the reduced form fixes the shock covariance only up to orthogonal rotations, and identifying restrictions select among them.

**Setting.** Let $y_t\in\mathbb{R}^n$, $t\in\mathbb{Z}$, and $p\ge 1$.

**Definition (structural VAR).** The structural VAR is

$$
A_0y_t=\sum_{j=1}^pA_jy_{t-j}+e_t,
$$

with $A_0$ invertible and $e_t$ serially uncorrelated, $E[e_t]=0$, $E[e_te_t^\top]=I_n$. Its reduced form is $y_t=\sum_{j=1}^pB_jy_{t-j}+u_t$ with $B_j=A_0^{-1}A_j$, $u_t=A_0^{-1}e_t$ and

$$
\Sigma_u=A_0^{-1}(A_0^{-1})^\top.
$$

If $\det(I_n-\sum_{j=1}^pB_jz^j)\neq 0$ for $\lvert z\rvert\le 1$, then the unique covariance-stationary solution is $y_t=\sum_{h\ge 0}\Phi_hu_{t-h}$, its structural impulse responses are $\Phi_hA_0^{-1}$, and its cumulative impulse-response matrix $(I_n-\sum_jB_j)^{-1}A_0^{-1}$ is well defined.

**Observational equivalence.** For any orthogonal $Q$, the parameters $(QA_0,\dots,QA_p)$ yield the same reduced form and the same second moments.

**Definition (identifying restrictions).** A set $R$ of restrictions (zero restrictions on $A_0$ or $A_0^{-1}$, long-run restrictions on the long-run impact matrix, or sign restrictions on impulse responses) globally identifies the model at $(A_0,\dots,A_p)$ if the only orthogonal $Q$ for which $(QA_0,\dots,QA_p)$ satisfies $R$ and a sign normalization (such as a positive diagonal of $A_0$) is $Q=I_n$. Exact identification by zero restrictions requires at least $n(n-1)/2$ restrictions.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. A. Sims (1980), [Macroeconomics and Reality](https://doi.org/10.2307/1912017), Econometrica 48(1), 1-48.
