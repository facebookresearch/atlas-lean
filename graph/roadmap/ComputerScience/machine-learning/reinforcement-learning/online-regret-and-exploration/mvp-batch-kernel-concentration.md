# Concentration of the batch-wise empirical kernels of modified Monotonic Value Propagation

Run [modified Monotonic Value Propagation](modified-monotonic-value-propagation.md) with inputs $S$, $A$, $H$, $K$ and $\delta$ on an MDP of its environment, with $\delta' = \delta/(200SAH^2K^2)$, and suppose that $K \ge SAH\log_2 K$. Write $(s, a) = (s_h^k, a_h^k)$ in each summand, $P_{s,a,h}$ for the true transition vector, $\hat P^k_{s,a,h}$ and $V^k_{h+1}$ for the estimates before episode $k$, $\mathbb{V}(p, v) = \langle p, v^2\rangle - \langle p, v\rangle^2$, $\Lambda = 6SAH(\log_2 K)^2 + \log(1/\delta')$, and $\sum_{k,h}$ for $\sum_{k=1}^K \sum_{h=1}^H$. Then with probability at least $1 - \delta'$ both

$$
\sum_{k,h} \big\langle \hat P^k_{s,a,h} - P_{s,a,h}, V^k_{h+1}\big\rangle \le \sum_{k,h} \max\big\{\big\langle \hat P^k_{s,a,h} - P_{s,a,h}, V^k_{h+1}\big\rangle, 0\big\} \le \sqrt{16(\log_2 K)\, \Lambda \sum_{k,h} \mathbb{V}(P_{s,a,h}, V^k_{h+1})} + 49SAH^2(\log_2 K)^3 + 8H(\log_2 K)\log\frac{1}{\delta'}
$$

and

$$
\sum_{k,h} \big\langle \hat P^k_{s,a,h} - P_{s,a,h}, (V^k_{h+1})^2\big\rangle \le 8H\sqrt{(\log_2 K)\, \Lambda \sum_{k,h} \mathbb{V}(P_{s,a,h}, V^k_{h+1})} + 49SAH^3(\log_2 K)^3 + 8H^2(\log_2 K)\log\frac{1}{\delta'}.
$$

## Expansion

This node states a precise result. A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Proof prerequisite: Lemma 5 of the source, with its Definition 1 of the profile $I^k_{s,a,h} = \max\{j : 2^{j-1} \le N^{k,\mathrm{all}}_h(s, a)\}$ (and $0$ before the first visit): if $K \ge SAH\log_2 K$, the number of possible total profiles $(I^k)_{k \le K}$ is at most $(4SAHK)^{SAH\log_2 K + 1}$.
- Proof prerequisite: Lemma 6 of the source, the uniform concentration bound (29) over all total profiles, all batches $2 \le l \le \log_2 K + 1$ and all admissible sequences of value vectors, stated with the expanded sample set of Definition 2.
- Proof prerequisite: Freedman's inequality in the form of Lemma 15 of the source, for a martingale $(M_n)$ with $M_0 = 0$ and increments bounded by $c$: $\Pr\big[|M_n| \ge 2\sqrt{2}\sqrt{\mathrm{Var}_n \log(1/\delta)} + 2\sqrt{\epsilon\log(1/\delta)} + 2c\log(1/\delta)\big] \le 2(\log_2(nc^2/\epsilon) + 1)\delta$, with $\mathrm{Var}_n$ the predictable quadratic variation; for its proof the source refers to Lemma 11 of Z. Zhang, Y. Zhou and X. Ji, "Model-free reinforcement learning: from clipped pseudo-regret to sample complexity", International Conference on Machine Learning (2021), 12653–12662, as listed in the source's references. As printed the right side is negative when $\epsilon > 2nc^2$, so a page should restrict $\epsilon$, for instance to $0 < \epsilon \le nc^2$. The graph's Freedman page is stated for processes with discrete steps, which covers the transition terms but not the reward terms, whose distributions on $[0, H]$ are arbitrary.
- Proof prerequisite: Lemma 16 of the source, $\mathrm{Var}(X^2) \le 4C^2\mathrm{Var}(X)$ for a random variable $X$ with $|X| \le C$ almost surely. The source words the hypothesis as "$C_{\max}$ is the largest possible value of $X$", which must be read as a bound on $|X|$: for $X$ uniform on $\{-1, 0\}$ the largest value is $0$ while $\mathrm{Var}(X^2) = 1/4$. Its applications satisfy the bound on $|X|$.

## Depends on

- [Modified Monotonic Value Propagation](modified-monotonic-value-propagation.md)

## Proof depends on

- [Freedman's maximal inequality for adaptive supermartingales](../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-maximal-inequality.md)

## Proof outline

The difficulty is the statistical dependence between $\hat P^k_{s,a,h}$ and $V^k_{h+1}$. Because each kernel changes only at visit counts $1, 2, 4, \dots$, the update times are described by few possible profiles, and a union bound over them, with Freedman's inequality for each fixed profile, decouples the two.

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4, Lemma 7 and its proof (Section 4.2, with the decomposition (27), and Appendix B.3), Definitions 1 and 2, Lemmas 5 and 6 (Section 4.2 and Appendices B.1 and B.2), and Lemmas 15 and 16 (Appendix A). [arXiv](https://arxiv.org/abs/2307.13586v4)
