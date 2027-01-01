# Generalization upper bound for the Gaussian linear learner

Use the one-step Gaussian linear learning problem with sample size $m$, noise dimension $D$, and data law $\mathcal D$. For score $a\in\mathbb R$ and label $y\in\{-1,1\}$, take $L^{(0)}(a,y)=\mathbf 1_{\{ya\le 0\}}$ and, for $\gamma>0$, take $L^{(\gamma)}(a,y)=\min\{1,\max\{0,1-ya/\gamma\}\}$. Write $L_{\mathcal D}^{(\gamma)}(h)$ for the expected loss on a fresh draw and $\widehat L_S^{(\gamma)}(h)$ for the mean loss on the $m$ entries of $S$. There is a universal constant $C>0$ such that for every $\epsilon>0$, $0<\delta\le 1/4$, and $0\le\gamma\le 1$, if $D\ge C\max\{m\ln(m/\delta),m\ln(1/\epsilon)\}$, with $\ln$ the natural logarithm, then

$$
\Pr_{S\sim\mathcal D^{\otimes m}}\left[\left|L_{\mathcal D}^{(\gamma)}(h_S)-\widehat L_S^{(\gamma)}(h_S)\right|\le\epsilon\right]\ge 1-\delta.
$$

Equivalently, the least nonnegative threshold $\epsilon_{\mathrm{gen}}(m,\delta)$ for this probability guarantee is at most $\epsilon$.

## Depends on

- [One-step Gaussian linear learning problem](one-step-gaussian-linear-learner.md)
- [Expected risk](risk.md)
- [Empirical risk](empirical-risk.md)

## Proof depends on

None.

## Sources

- Vaishnavh Nagarajan and J. Zico Kolter, "Uniform convergence may be unable to explain generalization in deep learning", NeurIPS (2019), arXiv:1902.04742v4, Section 3, Preliminaries; Section 3.1, Theorem 3.1; Appendix E, Lemma E.1, pp. 21–22.
