# Unique steady state for partial recruitment

This page concerns the infinite-population model of social foragers that leave a central nest for one of several sites and recruit unsuccessful nestmates to sites where others succeeded. It asks how many steady states the deterministic allocation map has when the recruitment probability is below one.

**Infinite-population model.** Foragers leave a central nest each round for one of $m$ sites. If a fraction $u_i$ goes to site $i$, a fraction $f_i(u_i)$ succeeds, with $f_i(0) = 0$, $f_i(x) < x$ for $x > 0$, $f_i' > 0$, $f_i'' < 0$ and $f_i(x) \to K_i < \infty$ as $x \to \infty$ (for example $f_i(x) = K_ix/(K_i + x)$, $K_i$ the resource abundance). Write $u_{i,n}$ for the fraction that goes to site $i$ in round $n$, $\mathbf{u}_n = (u_{1,n},\dots,u_{m,n})^{\mathrm T}$, $\mathbf{f}(\mathbf{u}_n) = (f_1(u_{1,n}),\dots,f_m(u_{m,n}))^{\mathrm T}$, $\mathbf{1} = (1,\dots,1)^{\mathrm T}$, and $\langle\cdot,\cdot\rangle$ for the standard inner product. Successful foragers return to their site. The unsuccessful fraction $1 - r_n$, $r_n = \sum_i f_i(u_{i,n})$, is recruited to site $i$ with probability $\rho f_i/r_n$ (communication, with recruitment probability $\rho \in [0,1]$) or spreads uniformly with probability $(1-\rho)/m$:

$$\mathbf{u}_{n+1} = \mathbf{f}(\mathbf{u}_n) + \big(1 - \langle\mathbf{1}, \mathbf{f}(\mathbf{u}_n)\rangle\big)\Big(\frac{\rho\,\mathbf{f}(\mathbf{u}_n)}{\langle\mathbf{1}, \mathbf{f}(\mathbf{u}_n)\rangle} + \frac{1-\rho}{m}\mathbf{1}\Big), \qquad \langle\mathbf{1}, \mathbf{u}_n\rangle = 1.$$

A steady state is an allocation $\mathbf{u}$ with $u_i \ge 0$ and $\langle\mathbf{1}, \mathbf{u}\rangle = 1$ that this map sends to itself.

**Theorem.** For $0 \le \rho < 1$ the infinite-population map has a unique steady state.

## Proof sketch

In the deterministic map, recruitment with $\rho < 1$ always reinjects a uniform share into every site, which forces a unique interior fixed point.

## Sources

- Hyunjoong Kim, Yoichiro Mori and Joshua B. Plotkin, "Finite Population Size Effects on Optimal Communication for Social Foragers", *SIAM Journal on Applied Mathematics* 84 (2024), 915–939, <https://doi.org/10.1137/23m1590007>. Preprint version: arXiv:2308.00298 (2023), Section 2.1.1 (steady state solution), <https://doi.org/10.48550/arXiv.2308.00298>.
