# Stability of the virus-free equilibrium

This page studies the virus-free state of a two-variable within-host model of viral load and effector T cells. It asks how the local stability of that state depends on a single combination of the model parameters.

**Model.** Viral load $V \ge 0$ and effector T cells $T > 0$ obey

$$\dot V = pV\Big(1 - \frac{V}{K}\Big) - c_T V T - cV, \qquad \dot T = s_T + r\,T\,G(V) - \delta_T T,$$

with replication rate $p$, carrying capacity $K$, non-immune clearance $c$, T-cell killing rate $c_T$, homeostatic supply $s_T$ and decay $\delta_T$ (so the uninfected T-cell level is $T_0 = s_T/\delta_T$), maximal activation rate $r$, and a bounded activation function with $G(0) = 0$ and $G'(V) > 0$ for $V > 0$ (for example the Hill function $G(V) = V^m/(V^m + k_T^m)$). All parameters are positive. Write $J(V, T)$ for the Jacobian matrix of the right-hand side,

$$J(V,T) = \begin{pmatrix} p\big(1 - \frac{V}{K}\big) - \frac{pV}{K} - c_T T - c & -c_T V \\ r\,T\,G'(V) & r\,G(V) - \delta_T \end{pmatrix}.$$

**Theorem.** Let $\lambda = p - c - c_T T_0$. The virus-free equilibrium $E_0 = (0, T_0)$ has Jacobian eigenvalues $-\delta_T$ and $\lambda$: it is a locally asymptotically stable node for $\lambda < 0$ (degenerate when $\lambda = -\delta_T$), non-hyperbolic at $\lambda = 0$, and a saddle for $\lambda > 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

At $V = 0$ the Jacobian is triangular, with entries $p - c - c_T T_0 = \lambda$ and $rG(0) - \delta_T = -\delta_T$, which gives the eigenvalues. The discriminant $(\lambda + \delta_T)^2 \ge 0$ rules out spirals. The threshold $\lambda = 0$ is a transcritical bifurcation: viral replication net of non-immune clearance must exceed the killing capacity of the resting T-cell pool, $\lambda > 0$ being the analogue of a within-host reproduction number $p/(c + c_T T_0) > 1$.

## Sources

- A. E. S. Almocera, G. Quiroz and E. A. Hernandez-Vargas, "Stability analysis in COVID-19 within-host model with immune response", Communications in Nonlinear Science and Numerical Simulation 95 (2021), 105584, Theorem 1 (Section 2.1), <https://doi.org/10.1016/j.cnsns.2020.105584>, PMCID: PMC7606083.
