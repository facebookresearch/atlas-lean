# Sparsity of finite-horizon $\ell^1$-penalized optimal control of Cucker–Smale flocks

This node covers the finite-horizon optimal control problem that Caponigro–Fornasier–Piccoli–Trélat pose for the controlled Cucker–Smale system, whose cost combines the distance from consensus with an $\ell^1$ penalty on the control, the sparsity of its extremals, the question they leave about non-sparse extremals, and the further directions they list.

Use the controlled system (9), the budget $M$ in (8) and $a$ as on the page [Controlled Cucker–Smale system with sparse $\ell^1$ control budget](controlled-cucker-smale-system-with-sparse-budget.md). Caponigro et al. (Section 5) consider, for a given weight $\gamma > 0$ (a number, unrelated to the function $\gamma$ of (12)), trajectories of (9) from $(x(0), v(0)) = (x_0, v_0)$ under (8) minimizing

$$
\int_0^T \Biggl( \sum_{i=1}^N \Bigl\| v_i(t) - \frac{1}{N} \sum_{j=1}^N v_j(t) \Bigr\|^2 + \gamma \sum_{i=1}^N \|u_i(t)\| \Biggr) dt, \tag{30}
$$

and characterize the optimal control through the Pontryagin minimum principle: adjoint vectors $p_x, p_v$ solve (31) with $p_{x_i}(T) = p_{v_i}(T) = 0$, and for almost every $t$ the control minimizes $\sum_i \langle p_{v_i}(t), w_i \rangle + \gamma \sum_i \|w_i\|$ over $\sum_i \|w_i\| \le M$ (32). They split the cotangent space into regions $O_1, \dots, O_5$ according to how many $\|p_{v_i}\|$ attain the maximum and how it compares with $\gamma$; on $O_1 \cup O_3$ the control is determined by (32) and componentwise sparse, on $O_2$ it is still componentwise sparse, and Proposition 5 shows that $O_4$ and $O_5$ are stratified manifolds of codimension at least two, $O_4$ (resp. $O_5$) being a union of submanifolds of codimension $2(k - 1)$ (resp. $2k$), with $k$ the number of active control components.

Problems posed by the source:

1. (**Non-sparse extremals; Section 5.**) "It is an open question of knowing whether the extremal may lie on the submanifolds $O_4$ or $O_5$ along a nontrivial interval of time."
2. (**Further directions; Section 6.**) The mean-field limit towards sparse control, including "infinite dimensional optimal control problems of a partial differential equation of Vlasov-type, prescribing the dynamics of the probability distribution of interacting agents"; controlling the number of clusters in the Cucker–Dong model; extending the approach to first-order models of Krause type; and "sparse controls which are optimal from complexity point of view (see Section 3.2), observability of Cucker–Smale system, social dynamics systems with noise."

## Expansion

A full expansion states problem (30) under constraint (8) as a definition page; states, as a theorem page, the sparsity of extremals on $O_1 \cup O_2 \cup O_3$ and Proposition 5 on the codimension of $O_4$ and $O_5$, with the adjoint system (31) and condition (32) written out; and keeps the question of item 1 as a page that states it as posed. The regions $O_1, \dots, O_5$ are introduced "in analogy with the analysis in Section 2", that is, with [Componentwise sparse feedback stabilization of the controlled Cucker–Smale system](componentwise-sparse-feedback-flocking-stabilization.md). The mean-field direction of item 2 is developed on the pages [Mean-field sparse optimal control problem for leaders and followers](mean-field-sparse-optimal-control-problem.md) and [Γ-convergence of finite leader–follower sparse optimal control to its mean-field limit](gamma-convergence-of-finite-agent-to-mean-field-optimal-control.md); the Krause-type direction would build on [Clustering in continuous-time and Eulerian bounded-confidence opinion dynamics](continuous-time-hegselmann-krause-mean-field-limit.md).

## Depends on

- [Controlled Cucker–Smale system with sparse $\ell^1$ control budget](controlled-cucker-smale-system-with-sparse-budget.md): the controlled system and the budget.

## Proof depends on

- [Controlled Cucker–Smale system with sparse $\ell^1$ control budget](controlled-cucker-smale-system-with-sparse-budget.md): the system to which the maximum principle is applied.

## Sources

- [M. Caponigro, M. Fornasier, B. Piccoli, and E. Trélat, Sparse stabilization and control of alignment models, *Math. Models Methods Appl. Sci.* 25 (2015), 521–564](https://doi.org/10.1142/S0218202515400059), Section 5, equations (30)–(32) and Proposition 5; Section 6.
