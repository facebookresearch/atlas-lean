# Consistency of the plugin superhedging estimator

In the setting of the [one-period superhedging price of a return distribution](one-period-superhedging-price-of-a-return-distribution.md), let $g$ be Borel measurable, and let $r_1, r_2, \dots$ be a time-homogeneous ergodic Markov chain on $\mathbb R_+^d$ with initial law $P_1$ and unique invariant law $P$, where $P_1 \ll P$. Then $\hat\pi_N(g) \to \pi_P(g)$ almost surely under the law of the chain.

## Depends on

- [One-period superhedging price of a return distribution](one-period-superhedging-price-of-a-return-distribution.md)

## Proof route

Concave envelopes are monotone along increasing unions: if $A_n \uparrow A$ then $\hat g_{A_n} \uparrow \hat g_A$, because the limit of the concave functions $\hat g_{A_n}$ is concave and dominates $g$ on $A$. By Lusin's theorem there are compact sets $K_n \uparrow$ in the support of $P$ with $P(K_n) \to 1$ on which $g$ is continuous, and then $\hat g_{K_n} \uparrow \hat g_P$. By Birkhoff's ergodic theorem and $P_1 \ll P$, the observed returns are almost surely dense in the support of $P$, so the envelope over the sample points in $K_n$ equals $\hat g_{K_n}$ by continuity, and evaluating at $\mathbf 1$ gives the limit.

## Sources

- J. Obłój and J. Wiesel, "Robust estimation of superhedging prices", *The Annals of Statistics* 49(1):508–530, 2021, <https://doi.org/10.1214/20-AOS1966>, read from arXiv:1807.04211v3, whose arXiv comment states that it merges the paper to appear in the journal with its online supplement: Section 2.1, Theorem 2.1; Appendix A, the proof of Theorem 2.1.
