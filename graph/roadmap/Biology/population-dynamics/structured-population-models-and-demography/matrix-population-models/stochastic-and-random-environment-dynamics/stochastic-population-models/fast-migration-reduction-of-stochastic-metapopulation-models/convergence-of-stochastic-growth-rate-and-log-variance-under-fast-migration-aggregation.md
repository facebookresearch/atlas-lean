# Convergence of stochastic growth rate and log-variance under fast-migration aggregation

A population structured into $q$ classes lives on $r$ patches, with state $x(t)\in\mathbb R_+^{qr}$. A Markov environment $\tau_t\in\{1,\dots,n\}$ selects, for each time step, a demographic matrix and a migration matrix. The migration matrix in environment $\eta$ is $P_\eta=\mathrm{diag}(P^i_\eta)_{i=1,\dots,q}$, where $P^i_\eta\in\mathbb R_+^{r\times r}$ gives the migration of class $i$ between patches and is assumed column-stochastic and primitive (individuals of every patch can eventually reach every other patch). Within one demographic step there are $k$ fast migration steps, and $H_{k,\eta}$ is the resulting one-step projection matrix in environment $\eta$. In the classical model, demography follows $k$ migrations. In the re-scaled model, survival acts on the fast scale: each migration step is accompanied by a survival factor whose $k$-fold product gives the slow survival, $H_{k,\eta}=\tilde D_\eta(S_{k,\eta}P_\eta)^k$.

**Hypotheses.** (H1) $H_{k,\eta}\to\bar H_\eta$ as $k\to\infty$, and for all large $k$ every $H_{k,\eta}$ is entrywise nonnegative. (H2) $\bar H_\eta=D_\eta G$ with $D_\eta\in\mathbb R_+^{qr\times q}$ and $G\in\mathbb R_+^{q\times qr}$ entrywise nonnegative, $G$ independent of $\eta$. (H3) each $D_\eta$ is row-allowable (every row has a positive entry) and $G$ is column-allowable (every column has a positive entry). The aggregated variables $y=Gx$ (class totals) then follow the reduced system $y(t+1)=GD_{\tau_{t+1}}y(t)$.

**Theorem.** Assume $q\ge1$ and $r\ge2$, so that $0<q<qr$. Let $\tau_t$ be an irreducible, aperiodic homogeneous Markov chain on the environments and assume (H1)–(H3). Suppose the aggregated set $\mathcal A_{ag}=\{GD_\eta\}$ is ergodic: for some $g\ge1$, every product of $g$ matrices from $\mathcal A_{ag}$, repetitions allowed, is entrywise positive. Measure population size by the total $N(t)=\sum_i x_i(t)$, where $x(t)=H_{k,\tau_t}\cdots H_{k,\tau_1}x(0)$. Then for all large $k$ every $H_{k,\eta}$ has a positive entry in every column, and the original system has a stochastic growth rate $\lambda_{S,k}>0$ and a scale $\sigma_k\ge0$ such that, for every initial law of the environment and every nonzero nonnegative $x(0)$, $t^{-1}\log N(t)\to\log\lambda_{S,k}$ almost surely, $t^{-1}\mathbb E\log N(t)\to\log\lambda_{S,k}$ and $t^{-1}\mathrm{Var}\log N(t)\to\sigma_k^2$; every $GD_\eta$ has a positive entry in every column and the reduced system has the same properties with constants $\hat\lambda_S>0$ and $\hat\sigma\ge0$; and

$$
\lim_{k\to\infty}\lambda_{S,k}=\hat\lambda_S,\qquad \lim_{k\to\infty}\sigma_k=\hat\sigma,
$$

When $\sigma_k>0$, $(\log N(t)-t\log\lambda_{S,k})/(\sigma_k\sqrt t)$ tends in distribution to a standard normal law, and likewise for the reduced system when $\hat\sigma>0$. Where the variance is positive, the asymptotically lognormal law of total population size can thus be computed from the $q$-dimensional reduced model.

## Remarks

The source's claims beyond the statement above. Under these hypotheses the original sets $\{H_{k,\eta}\}_\eta$ are themselves ergodic for all large $k$ (Sanz and Bravo de la Parra, Appendix B, Proposition 2). In the re-scaled survival model (Sanz and Bravo de la Parra, Section 2.2; Section 3.2), primitivity of each $P^i_\eta$ makes the per-class limit of $(S_{k,\eta}P_\eta)^k$ exist, and it is $\gamma^i_\eta v^i_\eta\mathbf 1^\top$. Here $v^i_\eta$ is the stationary migration distribution of class $i$, and $\gamma^i_\eta=\exp(\sum_\alpha v^{i,\alpha}_\eta\log s^{i,\alpha}_\eta)$ is the geometric mean of the patch survivals weighted by $v^i_\eta$. The reduced system therefore uses this geometric-mean survival rather than the arithmetic mean that arises when survival acts after migration.

## Proof sketch

Ergodicity of products of nonnegative matrices (the Furstenberg–Kesten and Cohen theory) gives existence of $\lambda_S$ and $\sigma^2$ and a central limit theorem for $\log\|x(t)\|$. Because $H_{k,\eta}\to D_\eta G$, products of the original matrices factor approximately through $G$. Continuity of the Lyapunov exponent and of the variance on ergodic sets then passes the limits to the reduced system. Survival applied at each fast step makes the limit a product of $s^{v}$ terms, which is where the geometric mean comes from.

## Related topics

- [Matrix population models](../../../README.md)

## Sources

- Luis Sanz and Rafael Bravo de la Parra, "Stochastic matrix metapopulation models with fast migration: Re-scaling survival to the fast scale", *Ecological Modelling* 418 (2020), 108829, <https://doi.org/10.1016/j.ecolmodel.2019.108829>. Preprint version: arXiv:2402.03888 (2024), Section 2 (re-scaled model and reduced system (modagreg3)), Section 3.2 (geometric-mean survival), Appendix A (Theorem 1), Appendix B (Hypotheses 1–3, Proposition 2, Theorem 3), <https://doi.org/10.48550/arXiv.2402.03888>.
