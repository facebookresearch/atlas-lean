# Auction design as regret-constrained learning

There are $n$ bidders and $m$ items; bidder $i$ has a valuation $v_i : 2^M \to \mathbb R_{\ge 0}$ drawn independently from $F_i$, and an auction $(g, p)$ maps bids to allocations and payments. For a parametrized class of auctions $(g^w, p^w)$, $w \in \mathbb R^d$, with utility $u_i^w(v_i, b) = v_i(g_i^w(b)) - p_i^w(b)$, the *expected ex post regret* of bidder $i$ is

$$
\mathrm{rgt}_i(w) = \mathbb E_{v \sim F}\Big[ \max_{v_i' \in V_i} u_i^w(v_i; (v_i', v_{-i})) - u_i^w(v_i; (v_i, v_{-i})) \Big],
$$

which, when $F$ has full support, vanishes for all $i$ exactly when the auction is dominant-strategy incentive compatible. Given $L$ sampled profiles $v^{(1)}, \dots, v^{(L)}$, the *empirical regret* $\widehat{\mathrm{rgt}}_i(w)$ replaces the expectation by the sample average, and auction learning minimizes empirical negated revenue subject to $\widehat{\mathrm{rgt}}_i(w) = 0$ for all $i$. The $\ell_{\infty,1}$ distance between auctions is

$$
\max_v \Big( \sum_{i,j} |g_{ij}(v) - g_{ij}'(v)| + \sum_i |p_i(v) - p_i'(v)| \Big),
$$

and $\mathcal N_\infty(\mathcal M, \epsilon)$ is the least number of $\epsilon$-balls covering the class $\mathcal M$ in this distance.

## Depends on

None.

## Proof depends on

None.

## Sources

- Paul Dütting, Zhe Feng, Harikrishna Narasimhan, David C. Parkes and Sai Srivatsa Ravindranath, "Optimal Auctions through Deep Learning", Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1706–1715, Section 2, equations (1)–(2) (pp. 1707–1708).
