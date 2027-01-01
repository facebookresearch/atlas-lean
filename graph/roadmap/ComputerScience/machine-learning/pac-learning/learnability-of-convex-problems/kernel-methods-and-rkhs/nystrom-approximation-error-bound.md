# Drineas-Mahoney error bound for the Nystrom approximation of Gram matrices

Sampling $c$ columns of a positive semidefinite Gram matrix with probabilities proportional to its diagonal yields, with probability at least $1-\delta$ under the sample-size condition below, a Nystrom approximation of rank at most $k$ whose spectral error exceeds the best rank-$k$ error by at most $\varepsilon\operatorname{tr}G$.

Let $G \in \mathbb{R}^{n \times n}$ be symmetric positive semidefinite with $\operatorname{tr}G > 0$, written $G = X^{\top}X$ with columns $x_i$ (so $G_{ii} = \|x_i\|_2^2$), with eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge 0$ and a best rank-$k$ approximation $G_k$, $1 \le k \le c$. Sample $c$ indices i.i.d. with probabilities $p_i = G_{ii}/\operatorname{tr}G$, let $C$ be the $n \times c$ matrix with columns $G_{:,i_t}/\sqrt{c\,p_{i_t}}$ and $W$ the $c \times c$ matrix with entries $G_{i_si_t}/(c\sqrt{p_{i_s}p_{i_t}})$. Let $W = \sum_j\mu_jv_jv_j^{\top}$ with $\mu_1 \ge \mu_2 \ge \dots \ge 0$ (ties broken by a fixed rule) and define the canonical spectral truncation $W_k^{+} = \sum_{j \le \min(k, \operatorname{rank}W)}\mu_j^{-1}v_jv_j^{\top}$.

**Theorem (Nystrom approximation; homogeneous form).** Let $\delta, \varepsilon \in (0,1)$. If $c \ge 4/(\delta\varepsilon^2)$, then with probability at least $1 - \delta$,

$$
\big\| G - C\,W_k^{+}C^{\top} \big\|_{2} \le \|G - G_k\|_{2} + \varepsilon\operatorname{tr}G ;
$$

if $c \ge 4k/(\delta\varepsilon^2)$, then with probability at least $1 - \delta$ the residual (which is positive semidefinite) satisfies $\| G - C\,W_k^{+}C^{\top}\|_{*} \le \sum_{j > k}\lambda_j + \varepsilon\operatorname{tr}G$, which also bounds its Frobenius norm. Both sides scale linearly under $G \mapsto aG$.

## Expansion

Let $Y$ be the matrix of rescaled sampled columns of $X$, so that $C = X^{\top}Y$, $W = Y^{\top}Y$, and with the canonical truncation $CW_k^{+}C^{\top} = X^{\top}PX$, where $P$ projects onto the span of the top $\min(k, \operatorname{rank}Y)$ left singular vectors of $Y$. For $A = XX^\top$ and $B = YY^\top$, each draw $Z = x_ix_i^\top/p_i$ has $\mathbb{E}Z = A$ and $\mathbb{E}\|Z\|_F^2 = (\operatorname{tr}G)^2$, so $\mathbb{E}\|B - A\|_F^2 \le (\operatorname{tr}G)^2/c$ and Markov's inequality gives $\|B - A\|_F \le \varepsilon\operatorname{tr}G/(2\sqrt{k'})$ with probability at least $1 - \delta$ when $c \ge 4k'/(\delta\varepsilon^2)$, $k' \in \{1, k\}$. The residual $X^\top(I - P)X$ has spectral norm $\|(I-P)A(I-P)\|_2 \le \lambda_{k+1}(B) + \|A - B\|_2 \le \lambda_{k+1}(A) + 2\|A - B\|_2$. For the trace, let $Q$ be the projection onto the span of the top $\min(k, \operatorname{rank}A)$ eigenvectors of $A$; eigenvalues with an index beyond the dimension are read as $0$. The variational principle gives $\operatorname{tr}((Q - P)B) \le 0$, hence $\operatorname{tr}((I-P)A) - \operatorname{tr}((I-Q)A) = \operatorname{tr}((Q-P)A) \le \|Q - P\|_F\|A - B\|_F \le 2\sqrt k\|A - B\|_F$. A good expansion adds pages for norm-squared sampling and the spectral-projection identity.

## Depends on

- [Kernel Gram matrix is positive semidefinite](../../../../../Analysis/hilbert-spaces/representer-theorem/pos-semidef-kernel-gram.md)
- [Spectral theorem for compact normal operators](../../../../../Analysis/operator-theory/spectral-theory/compact-normal-hilbert-basis.md)

## Proof depends on

- [Spectral theorem for compact normal operators](../../../../../Analysis/operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Kernel Gram matrix is positive semidefinite](../../../../../Analysis/hilbert-spaces/representer-theorem/pos-semidef-kernel-gram.md)

## Sources

- Petros Drineas, Michael W. Mahoney, *On the Nystrom method for approximating a Gram matrix for improved kernel-based learning*, Journal of Machine Learning Research 6 (2005), Section 4 (the Nystrom scheme with diagonal-based column sampling; its displayed error bound is not used here). [https://www.jmlr.org/papers/v6/drineas05a.html](https://www.jmlr.org/papers/v6/drineas05a.html)
- Ravi Kannan, Santosh Vempala, *Spectral Algorithms*, Foundations and Trends in Theoretical Computer Science 4(3-4) (2009), Chapter 2 (length-squared sampling, its second-moment identity and the resulting low-rank perturbation bounds). <https://doi.org/10.1561/0400000025>
