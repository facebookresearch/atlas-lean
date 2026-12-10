# Soft-thresholded rank-one penalized matrix decomposition

**Theorem (soft-thresholding solution).** Let $\iota$ be a finite set and $a \in \mathbb{R}^{\iota}$ with $a \neq 0$. Let $M = \max_i |a_i|$ and let $m$ be the number of indices $i$ with $|a_i| = M$. For $\Delta \in \mathbb{R}$ let $S(a, \Delta)$ be the vector with coordinates $S(a, \Delta)_i = \operatorname{sgn}(a_i)\max(|a_i| - \Delta, 0)$. For every $c \ge \sqrt{m}$ there is a $\Delta$ with $0 \le \Delta < M$ such that $S(a, \Delta) \neq 0$ and

$$u = \frac{S(a, \Delta)}{\lVert S(a, \Delta)\rVert_2}$$

satisfies $\lVert u\rVert_2 \le 1$ and $\lVert u\rVert_1 \le c$ and maximizes $w^{\mathsf T}a$ over all $w \in \mathbb{R}^{\iota}$ with $\lVert w\rVert_2 \le 1$ and $\lVert w\rVert_1 \le c$. Moreover, $\Delta = 0$ if $\lVert a\rVert_1 / \lVert a\rVert_2 \le c$, and otherwise $\Delta > 0$ and $\lVert u\rVert_1 = c$.

The sources state the formula without the condition $c \ge \sqrt{m}$.

## Remarks

The source's claims beyond the statement above.

**Problem.** Let $X\in\mathbb{R}^{n\times p}$ be a data matrix, for example the normalised adjacency matrix of a protein–protein interaction network (Cao et al., Abstract and Section 1). The rank-one penalized matrix decomposition with $L_1$ penalties, $\mathrm{PMD}(L_1, L_1)$ (Witten et al., Section 2.3, Eq. (2.11)), is

$$\max_{u\in\mathbb{R}^n,\,v\in\mathbb{R}^p} u^{\mathsf T}Xv\quad\text{s.t.}\quad \lVert u\rVert_2^2\le 1,\ \lVert v\rVert_2^2\le 1,\ \lVert u\rVert_1\le c_1,\ \lVert v\rVert_1\le c_2,$$

with $1\le c_1\le\sqrt n$ and $1\le c_2\le\sqrt p$ (smaller $c$ gives sparser factors; Witten et al., Section 2.4), and $\delta = u^{\mathsf T}Xv$ (Witten et al., Section 2.3, Eq. (2.11); Cao et al., Section 3.2, Eq. (6)). Without the $L_1$ constraints its solution is the leading singular triple of $X$ (Witten et al., Section 2.1). The identity

$$\tfrac12\big\lVert X - U\Delta V^{\mathsf T}\big\rVert_F^2 = \tfrac12\lVert X\rVert_F^2 - \sum_{r=1}^R\delta_r\,u_r^{\mathsf T}Xv_r + \tfrac12\sum_{r=1}^R\delta_r^2$$

holds for orthonormal columns $u_r, v_r$ and diagonal $\Delta = \operatorname{diag}(\delta_r)$, so with $R = 1$ the rank-one fit amounts to maximizing $u^{\mathsf T}Xv$, with $\delta = u^{\mathsf T}Xv$ (Witten et al., Theorem 2.1, Eq. (2.4)). Higher factors come from deflation $X_{r+1} = X_r - \delta_r u_r v_r^{\mathsf T}$ (Witten et al., Algorithm 2), and with $L_1$ constraints they are in general not orthogonal (Witten et al., Section 2.2).

**Algorithm.** The problem is biconvex (Witten et al., Section 2.1): for fixed $v$ it is the problem of the theorem with $a = Xv$, and for fixed $u$ with $a = X^{\mathsf T}u$. Alternate $u\leftarrow S(Xv,\Delta_1)/\lVert S(Xv,\Delta_1)\rVert_2$ and $v\leftarrow S(X^{\mathsf T}u,\Delta_2)/\lVert S(X^{\mathsf T}u,\Delta_2)\rVert_2$ until convergence, with $\Delta_1$ and $\Delta_2$ found by binary search, then set $\delta = u^{\mathsf T}Xv$ (Witten et al., Section 2.3 and Algorithm 3; Cao et al., Section 3.2 and Algorithm 3). In protein-complex detection, "matrix U is decomposed into several clusters (protein complexes)" (Cao et al., Section 3.3), and predicted complexes are matched to reference complexes by an overlap score with a threshold of $0.2$ (Cao et al., Section 3.2, Eq. (8)).

**The sources' formula.** Witten, Tibshirani and Hastie (2009), Lemma 2.2: "The solution satisfies $u = S(a,\Delta)/\lVert S(a,\Delta)\rVert_2$, with $\Delta = 0$ if this results in $\lVert u\rVert_1 \le c$; otherwise, $\Delta$ is chosen so that $\lVert u\rVert_1 = c$." Cao et al. (2018), Theorem 1: "The solution is $u = S(a,\Delta)/\lVert S(a,\Delta)\rVert_2$. If $\lVert u\rVert_1 \le c$, then $\Delta = 0$; otherwise, $\lVert u\rVert_1 = c$ s.t. $\Delta > 0$." Without the condition $c \ge \sqrt{m}$ this formula fails for $c < \sqrt{m}$ when the maximum of $|a_i|$ is attained more than once (see the Expansion).

## Expansion

Derived here, not stated by the cited sources. For $a = (1, 1)$ and $c = 1$, so that $m = 2$ and $c < \sqrt{m}$, the maximizers are all $u \ge 0$ with $u_1 + u_2 = 1$, while $S(a, \Delta)/\lVert S(a, \Delta)\rVert_2 = (1, 1)/\sqrt{2}$, with $\lVert\cdot\rVert_1 = \sqrt{2} > c$, for every $0 \le \Delta < 1$, and $S(a, \Delta) = 0$ for $\Delta \ge 1$; so no $\Delta$ gives $\lVert u\rVert_1 = c$.

## Sources

- B. Cao, S. Deng, H. Qin, P. Ding, S. Chen, G. Li, *Detection of protein complexes based on penalized matrix decomposition in a sparse protein–protein interaction network*, Molecules 23 (2018), 1460, Section 3.2, Theorem 1. <https://doi.org/10.3390/molecules23061460> (PMCID: PMC6100434)
- D. M. Witten, R. Tibshirani, T. Hastie, *A penalized matrix decomposition, with applications to sparse principal components and canonical correlation analysis*, Biostatistics 10 (2009), 515–534, Section 2.3, Lemma 2.2, and Appendix A.2. <https://doi.org/10.1093/biostatistics/kxp008>
