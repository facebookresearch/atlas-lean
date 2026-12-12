# One-period superhedging price of a return distribution

In a one-period market with $d$ risky assets, the vector of gross returns $r = S_{t+1}/S_t$ (componentwise) takes values in $\mathbb R_+^d$ and has law $P$; the riskless rate is $0$.

- For a Borel payoff $g : \mathbb R_+^d \to \mathbb R$, the *$P$-almost sure superhedging price* is

    $$\pi_P(g) = \inf\{x \in \mathbb R : x + H(r - \mathbf 1) \ge g(r) \text{ for } P\text{-almost every } r, \text{ for some } H \in \mathbb R^d\}.$$

- $\mathcal M$ is the set of probability measures $Q$ on $\mathbb R_+^d$ with $E_Q[r] = \mathbf 1$, and *no arbitrage* $\mathrm{NA}(P)$ holds if some $Q \in \mathcal M$ is equivalent to $P$.
- For $A \subseteq \mathbb R_+^d$, the *concave envelope* $\hat g_A(x)$ is the infimum of $u(x)$ over closed concave $u : \mathbb R_+^d \to \mathbb R$ with $u \ge g$ on $A$, and $\hat g_P$ is defined in the same way with $u \ge g$ $P$-almost surely; then $\pi_P(g) = \hat g_P(\mathbf 1)$.
- Given observed returns $r_1, \dots, r_N$ with empirical measure $\hat P_N$, the *plugin estimator* is $\hat\pi_N(g) = \pi_{\hat P_N}(g)$, which equals $\hat g_A(\mathbf 1)$ for $A = \{r_1, \dots, r_N\}$.

## Sources

- J. Obłój and J. Wiesel, "Robust estimation of superhedging prices", *The Annals of Statistics* 49(1):508–530, 2021, <https://doi.org/10.1214/20-AOS1966>, read from arXiv:1807.04211v3, whose arXiv comment states that it merges the paper to appear in the journal with its online supplement: Section 1, (1.1) and the definition of no arbitrage; Section 2, (2.1), Definition 2.3 and (2.3); the notation paragraph for $\mathcal M$.
