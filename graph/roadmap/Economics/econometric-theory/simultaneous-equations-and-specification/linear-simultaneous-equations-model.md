# Linear simultaneous equations model

A **linear simultaneous equations model** (SEM) with $G$ endogenous variables $y_t \in \mathbb{R}^G$ and $K$ exogenous variables $x_t \in \mathbb{R}^K$ is the system of structural equations

$$
B y_t + \Gamma x_t = u_t, \qquad t = 1, \dots, n,
$$

where $B$ is a nonsingular $G \times G$ matrix, $\Gamma$ is a $G \times K$ matrix, and the structural disturbances satisfy $\mathbb{E}[u_t \mid x_t] = 0$ and $\mathbb{E}[u_t u_t^\top \mid x_t] = \Sigma$ with $\Sigma$ positive definite. The exogenous second-moment matrix $\mathbb{E}[x_t x_t^\top]$ is assumed nonsingular. A **structure** is a triple $(B, \Gamma, \Sigma)$ of this kind. Write $A = [\,B \;\; \Gamma\,]$ for the $G \times (G+K)$ matrix of structural coefficients, whose $g$-th row $a_g$ collects the coefficients of the $g$-th structural equation.

**Reduced form.** The **reduced form** of the structure $(B, \Gamma, \Sigma)$ is the pair $(\Pi, \Omega)$ with

$$
\Pi = -B^{-1}\Gamma, \qquad \Omega = B^{-1}\Sigma B^{-\top},
$$

so that $y_t = \Pi x_t + v_t$ with $v_t = B^{-1} u_t$ and $\mathbb{E}[v_t v_t^\top \mid x_t] = \Omega$.

**Observational equivalence.** Two structures $(B, \Gamma, \Sigma)$ and $(\tilde B, \tilde \Gamma, \tilde \Sigma)$ are **observationally equivalent** when they have the same reduced form $(\Pi, \Omega)$.

**A priori restrictions and normalization.** Prior information on the first equation is expressed as linear homogeneous restrictions $a_1 \Phi = 0$ for a known $(G+K) \times R$ matrix $\Phi$ of rank $R$; the leading case is exclusion restrictions, where each column of $\Phi$ is a standard basis vector selecting a variable that does not appear in the first equation. A normalization, such as setting the coefficient of $y_{1t}$ in the first equation equal to $1$, fixes the scale of $a_1$.

**Identification.** The first structural equation is **identified** if every structure that is observationally equivalent to the true one and satisfies the restrictions and normalization of the first equation has the same first row $a_1$.

## Depends on

None.

## Sources

- Tjalling C. Koopmans, "Identification Problems in Economic Model Construction", *Econometrica* 17(2):125–144, 1949, [doi:10.2307/1905689](https://doi.org/10.2307/1905689).
