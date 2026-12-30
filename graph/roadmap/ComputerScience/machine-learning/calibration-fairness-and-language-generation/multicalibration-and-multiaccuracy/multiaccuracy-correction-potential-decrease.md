# Each multiaccuracy correction decreases the squared distance to the Bayes predictor

Let $X$ be a measurable space and $D$ a probability distribution on $X \times \{0,1\}$. For $(x,y) \sim D$, let $\kappa(x,\cdot)$ be a conditional distribution of $y$ given $x$. The Bayes predictor is $p^*(x) = \kappa(x,\{1\}) = \mathbb{E}[y \mid x]$.

Let $p : X \to [0,1]$ be a measurable predictor and $c : X \to [-1,1]$ a measurable auditor. The auditor may be any member of a collection $\mathcal{C}$, for example an indicator of a subpopulation. Let $\alpha \ge 0$ and write $\Pi_{[0,1]}$ for projection onto $[0,1]$.

If $\mathbb{E}[c(x)(y - p(x))] \ge \alpha$, then the update $p'(x) = \Pi_{[0,1]}\big(p(x) + \alpha c(x)\big)$ satisfies

$$
\mathbb{E}\big[(p'(x) - p^*(x))^2\big] \le \mathbb{E}\big[(p(x) - p^*(x))^2\big] - \alpha^2 .
$$

For any $v \in \mathbb{R}$, if $\mathbb{E}[c(x)(y-v)\mathbf{1}[p(x)=v]] \ge \alpha$, the same bound holds with the update applied only where $p(x)=v$ and $p'(x)=p(x)$ elsewhere. When $\alpha=0$, both updates leave $p$ unchanged.

## Informally uses

- [Multiaccurate predictors](multiaccurate-predictor.md): Algorithm 3.1 of Hébert-Johnson et al. updates a set when the estimated residual exceeds the query-adjusted threshold in absolute value. Its output is α-multi-AE on the given sets (Claim 3.1), a related indicator-set criterion. Kim et al.'s Multiaccuracy Boost gives multiaccuracy for bounded auditors (Appendix B.2, Lemma 6).

## Sources

- U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, "Multicalibration: Calibration for the (Computationally-Identifiable) Masses", ICML (2018). In arXiv:1711.08513v2, titled "Calibration for the (Computationally-Identifiable) Masses", see the proofs of Lemmas 3.2 and 3.6 for projected updates on sets and level sets of a finite universe.
- M. P. Kim, A. Ghorbani, J. Zou, "Multiaccuracy: Black-Box Post-Processing for Fairness in Classification", AIES (2019), arXiv:1805.12317v2: Appendix B.2, Lemma 6, a related analysis with the cross-entropy as potential and multiplicative updates.
