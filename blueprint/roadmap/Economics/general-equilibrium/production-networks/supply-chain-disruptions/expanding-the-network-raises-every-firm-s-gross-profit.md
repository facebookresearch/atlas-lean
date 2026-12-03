# Expanding the network raises every firm's gross profit

In the [supply-chain economy](supply-chain-economy-and-exogenous-network-equilibrium.md), suppose aggregate productivity is supermodular at the extensive margin, as defined in [aggregate productivity and endogenous network equilibrium](aggregate-productivity-and-endogenous-network-equilibrium.md). Let $G_1 \subseteq G_2$ be feasible networks in which every pair has positive total bargaining power, and let $\pi_i(G)$ be the gross profits given by [bargaining profits in an exogenous network](bargaining-profits-in-an-exogenous-network.md).

**Theorem.** $\pi_i(G_2) \ge \pi_i(G_1)$ for every firm $i$.

**Proof.**

- *Monotonicity of $A$.* If $G \subseteq G'$ then $A(G) \le A(G')$, because a planner restricted to $G'$ can replicate every allocation available under $G$.
- *Zero bargaining power.* If $\theta_i = 0$, every partner of $i$ in $G_1$ or $G_2$ has positive bargaining power, so [firms without bargaining power earn zero gross profit](firms-without-bargaining-power-earn-zero-gross-profit.md) gives $\pi_i(G_2) = \pi_i(G_1) = 0$.
- *Reduction.* If $\theta_i > 0$, fix $T \subseteq N\setminus\{i\}$. By part 3 of [bargaining profits in an exogenous network](bargaining-profits-in-an-exogenous-network.md), $\psi_i(T)$ is well defined and nonnegative, so, since $L > 0$, it suffices to show

    $$A(G_2|_{T\cup\{i\}}) - A(G_2|_T) \ge A(G_1|_{T\cup\{i\}}) - A(G_1|_T).$$

- *Setup.* For $k = 1, 2$, let $D_k = G_k|_{T\cup\{i\}}\setminus G_k|_T$, the pairs of $G_k$ that join $i$ to a firm of $T$. Then $G_k|_{T\cup\{i\}} = G_k|_T \cup D_k$, and $G_1 \subseteq G_2$ gives $G_1|_T \subseteq G_2|_T$ and $D_1 \subseteq D_2$.
- *First inequality.* By monotonicity,

    $$A(G_2|_T \cup D_2) - A(G_2|_T) \ge A(G_2|_T \cup D_1) - A(G_2|_T).$$

- *Second inequality.* Enumerate $D_1 = \{e_1, \dots, e_m\}$, and for $r \le m$ let $H^k_r = G_k|_T \cup \{e_1, \dots, e_r\}$. Each $e_r$ involves $i$, so $e_r \notin H^2_{r-1}$, and $H^1_{r-1} \subseteq H^2_{r-1}$. Supermodularity gives

    $$A(H^2_r) - A(H^2_{r-1}) \ge A(H^1_r) - A(H^1_{r-1})$$

    for each $r$. Summing over $r$ yields

    $$A(G_2|_T \cup D_1) - A(G_2|_T) \ge A(G_1|_T \cup D_1) - A(G_1|_T).$$

Combining the two inequalities gives the reduced claim. ∎

## Depends on

- [Aggregate productivity and endogenous network equilibrium](aggregate-productivity-and-endogenous-network-equilibrium.md)
- [Bargaining profits in an exogenous network](bargaining-profits-in-an-exogenous-network.md)

## Proof depends on

- [Bargaining profits in an exogenous network](bargaining-profits-in-an-exogenous-network.md)
- [Firms without bargaining power earn zero gross profit](firms-without-bargaining-power-earn-zero-gross-profit.md)

## Sources

- D. Acemoglu and A. Tahbaz-Salehi, "The macroeconomics of supply chain disruptions", *Review of Economic Studies*, 2025, <https://doi.org/10.1093/restud/rdae038>: Section 3.3, Theorem 3, with its proof in Appendix A. Locators are to the working paper of October 2023, whose text was read, by PDF page; the published numbering was not checked. Pages 16 and 36.
