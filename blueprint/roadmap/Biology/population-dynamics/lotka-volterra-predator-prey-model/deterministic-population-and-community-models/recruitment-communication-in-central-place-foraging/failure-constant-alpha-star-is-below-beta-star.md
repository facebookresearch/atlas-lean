# Failure constant alpha-star is below beta-star

This page concerns two constants that control how often every forager fails in the finite-population model of social foragers with Michaelis–Menten success. It compares the per-forager failure bound with a min–max of site failure terms over the simplex of allocations.

**Setting.** There are $m \ge 2$ foraging sites with resource abundances $K_i > 0$, and $K_{\min} = \min_i K_i$. With the Michaelis–Menten response $f_i(x) = K_ix/(K_i + x) = x\phi_i(x)$, a forager at site $i$ fails with probability $1 - \phi_i(x) = x/(K_i + x)$ when a fraction $x$ of the foragers is there. Let $\alpha_* = 1/(1 + K_{\min})$, an upper bound on the per-forager failure probability, since $x/(K_i + x) \le 1/(1 + K_i)$ for $x \le 1$. The simplex is the set of $\mathbf{u} = (u_1,\dots,u_m)^{\mathrm T}$ with $\sum_i u_i = 1$ and $0 \le u_i \le 1$. On it, $G_i(\mathbf u) = \bigl(u_i/(u_i + K_i)\bigr)^{u_i}$ (with $0^0 = 1$), so that $G_i(\mathbf u)^\xi$ is the probability that all $u_i\xi$ foragers at site $i$ fail.

**Lemma.** For $m \ge 2$ sites with abundances $K_i > 0$, with $\alpha_* = 1/(1 + K_{\min})$, $\beta_* = \min_{\mathbf{u}}\max_i G_i(\mathbf{u}) \in (\alpha_*, 1]$ over the simplex.

## Sources

- Hyunjoong Kim, Yoichiro Mori and Joshua B. Plotkin, "Finite Population Size Effects on Optimal Communication for Social Foragers", *SIAM Journal on Applied Mathematics* 84 (2024), 915–939, <https://doi.org/10.1137/23m1590007>. Preprint version: arXiv:2308.00298 (2023), Section 4.2 (lemma $\alpha_* < \beta_* \le 1$), <https://doi.org/10.48550/arXiv.2308.00298>.
