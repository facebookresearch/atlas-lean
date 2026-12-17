# Selecting the best candidate by repeated trials

Let $c_0, \dots, c_{m-1}$ be candidates, each with an unknown acceptance probability $p_i$ of a probabilistic test. The selection procedure runs the test $t$ times on each candidate, computes empirical frequencies $\hat p_i$, and returns a candidate with maximal success count. If each estimate satisfies $|\hat p_i - p_i| \le \varepsilon$ except with probability $\eta$ (for $\varepsilon \ge 0$ and independent runs of each candidate, each accepting with probability $p_i$, Hoeffding's inequality gives $\eta \le 2e^{-2t\varepsilon^2}$), then the selected candidate $c_{\hat \imath}$ satisfies

$$p_{\hat\imath} \ge \max_i p_i - 2\varepsilon$$

except with probability at most $m\eta$. No independence between the estimates of different candidates is needed for the selection step itself.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, Journal of Machine Learning Research 7 (2006), 1079–1105, Section 3, Algorithm 1 and Theorem 6, for independent rewards in $[0,1]$ (their $\varepsilon$ is the $2\varepsilon$ here; they give no form with a per-candidate failure probability $\eta$). The selection step from $\varepsilon$-accurate estimates, by a union bound over the candidates, is derived here.
- O. Goldreich, *Computational Complexity: A Conceptual Perspective*, the author's draft of the appendices, May 2007 (published by Cambridge University Press, 2008), Appendix D.1.2.3 (Hoeffding's inequality, Eq. (D.6)) and D.1.2.4 ($(\varepsilon,\delta)$-approximations), for the concentration step; the selection step is not stated there.
