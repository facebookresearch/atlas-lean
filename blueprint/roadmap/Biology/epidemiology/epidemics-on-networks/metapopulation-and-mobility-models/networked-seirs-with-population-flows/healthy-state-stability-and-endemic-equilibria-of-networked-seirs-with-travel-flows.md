# Healthy-state stability and endemic equilibria of networked SEIRS with travel flows

**Setting.** $n$ sub-populations of constant sizes $N_i$ are connected by travel: a fraction $\gamma_j$ of node $j$ leaves per unit time and a share $w_{ij}$ of those travelers arrives at node $i$, with total inflow equal to total outflow at every node (Assumption 1). Local SEIRS dynamics with infection, incubation, recovery and immunity-loss rates $\beta_i, \sigma_i, \delta_i, \alpha_i > 0$ give, for the proportions $(s_i,e_i,x_i,r_i)$,

$$\dot s_i = \alpha_ir_i - (\beta_ix_i + \gamma_i)s_i + \sum_{j\ne i}\frac{N_j}{N_i}w_{ij}\gamma_js_j, \qquad \dot e_i = \beta_ix_is_i - (\sigma_i + \gamma_i)e_i + \sum_{j\ne i}\frac{N_j}{N_i}w_{ij}\gamma_je_j,$$

$$\dot x_i = \sigma_ie_i - (\delta_i + \gamma_i)x_i + \sum_{j\ne i}\frac{N_j}{N_i}w_{ij}\gamma_jx_j, \qquad \dot r_i = \delta_ix_i - (\alpha_i + \gamma_i)r_i + \sum_{j\ne i}\frac{N_j}{N_i}w_{ij}\gamma_jr_j.$$

With $B = \operatorname{diag}(\beta_i)$, $\Sigma = \operatorname{diag}(\sigma_i)$, $D = \operatorname{diag}(\delta_i)$, $\Gamma = \operatorname{diag}(\gamma_i)$ and the flow matrix $\Phi = N^{-1}W\Gamma N$, let

$$U = \begin{bmatrix} -\Sigma - \Gamma + \Phi & B \\ \Sigma & -D - \Gamma + \Phi \end{bmatrix}.$$

**Theorem.** Under Assumptions 1–2 (positive rates, initial proportions summing to one):
1. (Lemma 5, Proposition 2) Proportions stay in $[0,1]$ and sum to one at every node, and the healthy state $(\mathbf 1, \mathbf 0, \mathbf 0, \mathbf 0)$ is always an equilibrium.
2. (Proposition 3, Corollary 1) If the spectral abscissa $s(U) < 0$, the healthy state is locally exponentially stable; if $s(U) > 0$, it is unstable.
3. (Theorem 1) If the Jacobian at the healthy state has distinct eigenvalues, no permissible perturbation of the travel rates $\gamma_i$ (keeping inflow equal to outflow) changes the local stability of the healthy state.
4. (Theorems 2–3) Let $z(t) = (s(t), e(t), x(t), r(t))$ be a solution started at time $t_0$, $X(t) = \operatorname{diag}(x_i(t))$ and $A = \operatorname{diag}(\alpha_i)$, and write the system as $\dot z = H(t)z$ with $H(t) = -Q(t) + M(t)$, where $Q(t) = \operatorname{diag}\big(BX(t) + \Gamma,\ \Sigma + \Gamma,\ D + \Gamma,\ A + \Gamma\big)$ and $M(t)$ is the block matrix with block rows $(\Phi, 0, 0, A)$, $(BX(t), \Phi, 0, 0)$, $(0, \Sigma, \Phi, 0)$ and $(0, 0, D, \Phi)$ (the source's (7)–(10)). The source's Theorem 2 prints "If $\inf_{t \ge t_0} s(-Q(t) + M(t)) > 0$, then there exists an endemic equilibrium such that $z^* \gg 0$", without saying which solution the condition concerns; its proof also uses Assumption 3 (the travel graph with weights $w_{ij}$ is $K$-strongly connected) through Lemma 6. This hypothesis is never satisfied: the shares $w_{ij}$, $i \ne j$, sum to one, so the vector $v = (\nu, \nu, \nu, \nu)$ with $\nu = (N_1, \dots, N_n)$ satisfies $v^\top H(t) = 0$ for every $t$ (the model conserves node sizes), and $H(t)$ is Metzler, hence $s(-Q(t) + M(t)) = s(H(t)) = 0$. Theorem 2 thus gives no existence result for this model, and the page records it only as the source's statement. (Theorem 3) If $\beta_i \ge \gamma_i$ for every $i$, an endemic equilibrium, when it exists, is unique.

## Expansion

At the healthy state the Jacobian is block lower triangular: the recovered block $-A - \Gamma + \Phi$ is stable by Gershgorin's theorem because $\gamma_i = \sum_{j\ne i}\phi_{ij}$, so stability is decided by the exposed–infected block $U$, a Metzler matrix whose spectral abscissa has the sign of $\rho(-\Lambda^{-1}N) - 1$ for its diagonal–off-diagonal splitting (Proposition 1), i.e. a network reproduction number. Intuitively, travel only moves individuals between nodes without changing their epidemiological state, consistent with the fact that flows that conserve node sizes cannot by themselves move the system across the stability threshold when the spectrum is simple. The model is used to evaluate travel restrictions and to estimate how infections move between counties (the paper's case study uses Minnesota COVID-19 data).

## Sources

- Brooks A. Butler, Raphael Stern and Philip E. Paré, "Analysis and applications of population flows in a networked SEIRS epidemic process", arXiv:2309.11588 (2023), Section 3 (model, Assumptions 1–2, Lemma 5), Section 4 (Propositions 1–3, Corollary 1, Theorems 1–3), <https://doi.org/10.48550/arXiv.2309.11588>. Published version: IEEE Transactions on Network Science and Engineering 11 (2024) 6664–6677, <https://doi.org/10.1109/tnse.2024.3468991>.
