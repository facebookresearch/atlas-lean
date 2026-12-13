# Markovian equity market and optimal relative arbitrage

A market has a money market with zero interest rate and $n$ stocks whose capitalizations $X(t) = (X_1(t), \dots, X_n(t))' \in (0, \infty)^n$ follow

$$dX_i(t) = X_i(t)\Big(b_i(X(t))\,dt + \sum_{k=1}^n s_{ik}(X(t))\,dW_k(t)\Big), \qquad i = 1, \dots, n,$$

for continuous $b_i, s_{ik} : (0, \infty)^n \to \mathbb R$ and an $n$-dimensional Brownian motion $W$; set $a(x) = s(x)s(x)'$.

- An *investment strategy* $\pi$ is a progressively measurable $\mathbb R^n$-valued process with $\int_0^T (|\pi' b(X)| + \pi' a(X)\pi)\,dt < \infty$ almost surely for every $T$; its wealth from initial capital $v > 0$ solves $dV^{v,\pi}(t) = V^{v,\pi}(t)\sum_i \pi_i(t)\,dX_i(t)/X_i(t)$. The *market portfolio* has weights $\mu_i = X_i/(X_1 + \cdots + X_n)$, and its wealth is proportional to the total capitalization $X_1 + \cdots + X_n$.
- $\pi$ is an *arbitrage relative to* $\rho$ over $[0, T]$ if $P(V^{1,\pi}(T) \ge V^{1,\rho}(T)) = 1$ and $P(V^{1,\pi}(T) > V^{1,\rho}(T)) > 0$.
- The *standing assumptions* are:
    - $s(x)$ is invertible for every $x \in (0, \infty)^n$;
    - the capitalization equation has a weak solution from every $x \in (0, \infty)^n$, unique in distribution and with values in $(0, \infty)^n$, with law $P_x$;
    - for $\Theta(x) = s(x)^{-1}b(x)$, the integrals $\int_0^T (|b_i(X)| + a_{ii}(X) + \Theta_i^2(X))\,dt$ are finite almost surely for every $T$;
    - $x_i b_i(x) = \sum_j x_i x_j a_{ij}(x)D_jH(x)$ for some $H \in C^2((0, \infty)^n)$;
    - the function $G$ defined below takes values in $(0, \infty)$, is continuous on $[0, \infty) \times (0, \infty)^n$ and of class $C^{1,2}$ on $(0, \infty) \times (0, \infty)^n$, and solves $\partial_\tau G = LG - kG$ there with $G(0, \cdot) = g$, where $L$ is the generator of $X$.
- With $H$ as in the standing assumptions, $g(x) = e^{-H(x)}(x_1 + \cdots + x_n)$,

    $$k(x) = -\sum_{i,j} \frac{x_i x_j a_{ij}(x)}{2}\big(D^2_{ij}H(x) + D_iH(x)D_jH(x)\big),$$

    and

    $$G(\tau, x) = E_{P_x}\Big[g(X(\tau))\exp\Big(-\int_0^\tau k(X(t))\,dt\Big)\Big].$$

- With the *deflator*

    $$Z(t) = \exp\big(-\int_0^t \Theta(X)'\,dW - \frac12\int_0^t \|\Theta(X)\|^2\,ds\big)$$

    the *relative arbitrage function* is

    $$U(T, x) = \frac{E_{P_x}[Z(T)(X_1(T) + \cdots + X_n(T))]}{x_1 + \cdots + x_n}, \qquad (T, x) \in [0, \infty) \times (0, \infty)^n,$$

    the smallest proportion of the initial total capitalization from which the total capitalization at $T$ can be matched almost surely.

- The operator $\hat L$ acts on $f \in C^2((0, \infty)^n)$ by

    $$\hat Lf(x) = \frac12\sum_{i,j} x_i x_j a_{ij}(x) D^2_{ij}f(x) + \sum_i x_i \Big(\sum_j \frac{x_j a_{ij}(x)}{x_1 + \cdots + x_n}\Big) D_if(x).$$

## Sources

- D. Fernholz and I. Karatzas, "On optimal arbitrage", *The Annals of Applied Probability* 20(4):1179–1204, 2010, <https://doi.org/10.1214/09-AAP642>, read from the IMS electronic reprint arXiv:1010.4987v1, which differs from the original only in pagination and typographic detail: Sections 2–4, (2.1), (3.1), (3.2) and (4.1); Section 5, (5.1)–(5.2); Section 6, (6.1)–(6.2); Section 8, (8.1)–(8.3) and Assumptions B, C and D; Section 9, (9.1)–(9.4) and Assumption E; Section 1, (1.2).
