# Central limit theorem and stickiness of Fréchet means on spiders

**Setting.** The space $T_3$ of phylogenetic trees with three leaves and one interior edge length is the **3-spider**: three half-lines (legs) glued at a common origin $C$, the star tree. More generally, for $p \ge 1$, a $p$-spider $S_p$ has legs $L_1,\dots,L_p$, each isometric to $[0,\infty)$, with the intrinsic (geodesic) metric. Distances between points on the same leg are differences, and distances between points on different legs pass through $C$. A probability measure $Q$ on $S_p$ decomposes as

$$Q(A) = w_0\,Q_0(A\cap C) + \sum_{k=1}^p w_k\,Q_k(A\cap L_k),$$

with weights $w_k \ge 0$ summing to $1$, where $Q_k$ is a probability on the open leg $L_k\setminus\{C\}$ with mean $\nu_k = \int u\,Q_k(du) > 0$ (on a leg of zero weight, $\nu_k$ is any positive number). Let $X_1, X_2,\dots$ be i.i.d. with law $Q$ and finite second moment.

**Theorem.** Assume $w_0 = 0$ and write $v_k = w_k\nu_k$. The intrinsic (Fréchet) mean $\mu_I$, the minimizer of $x\mapsto\mathbb{E}\,d(x,X_1)^2$, exists and is unique, and for every $n \ge 1$ the sample Fréchet mean $\bar X_n$, the minimizer of $x\mapsto\frac1n\sum_{i\le n}d(x,X_i)^2$, exists, is unique and is a measurable function of the sample.

For a leg $a$, the **fold onto $L_a$** is the map $\phi_a: S_p\to\mathbb{R}$ sending a point of $L_a$ at distance $u$ from $C$ to $u$, and a point of any other leg at distance $u$ to $-u$; let $Y_i = \phi_a(X_i)$, so that $Y_1$ is square-integrable and $\mathbb{E}\,Y_1 = v_a - \sum_{b\ne a}v_b$.

1. If $v_a > \sum_{b\ne a}v_b$ for some leg $a$, then $\mu_I \in L_a$ at distance $v_a - \sum_{b\ne a}v_b$ from $C$. Almost surely $\bar X_n\in L_a$ for all sufficiently large $n$, and $\sqrt n\,(\phi_a(\bar X_n) - \phi_a(\mu_I))$ converges in distribution to $N(0,\sigma_a^2)$ with $\sigma_a^2 = \operatorname{Var} Y_1$ (a point mass at $0$ if $\sigma_a^2 = 0$).
2. If $v_a = \sum_{b\ne a}v_b$ for some leg $a$ and every other leg is strictly subcritical, $v_b < \sum_{c\ne b}v_c$ for all $b\ne a$ (so $a$ is the unique **critical** leg), then $\mu_I = C$. Almost surely $\bar X_n \in L_a\cup\{C\}$ for all sufficiently large $n$, and $\sqrt n\,\phi_a(\bar X_n)$ converges in distribution to $\max(Z,0)$, the **positive part** of $Z\sim N(0,\sigma_a^2)$ with $\sigma_a^2 = \mathbb{E}\,Y_1^2 > 0$. The limit has an atom of mass $1/2$ at $0$, and the probability that $\bar X_n = C$ tends to $1/2$ (partial stickiness).
3. If $v_a < \sum_{b\ne a}v_b$ for every $a$, then $\mu_I = C$, and almost surely there is a finite random sample size $N$, depending on the sample path, such that $\bar X_n = C$ for all $n\ge N$; in particular $\sqrt n\,d(\bar X_n,\mu_I)\to 0$ almost surely and in distribution.

In case 3 the sample mean is **sticky**: almost surely it equals the star tree exactly for all large samples.

As of 8 December 2026, the statement above is proved in this library (`frechet_mean_clt_and_stickiness`; Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`, `Classical.choice`, `Quot.sound`, as verified at commit 85cea4446146bc0859d9823325e2250a734b1ec1).

## Remarks

**The source's claims beyond the statement above.** Shen, Patrangenaru and Moore state the result as their Theorem 2 (Section 3, p. 5 of the arXiv preprint), which they attribute to Hotz et al. Its part (ii) reads: "If there exists $a \in \overline{1, p}$ such that $w_a \nu_a = \sum_{b \neq a} w_b \nu_b$, then, after folding the legs $L_b$, $b \neq a$, into one half line opposite to $L_a$, $\sqrt{n}(\bar{X}_{n,I})$ has asymptotically the distribution of the absolute value of a normal distribution."

This claim does not hold; see the description.

Their Corollary 3 (p. 5): "Under the assumptions of Theorem 2 (iii), we say that the sample mean is sticky, a condition that can be readily verified for data on a spider." (italics not reproduced). Their abstract (p. 1): "One also represents four leafs tree data in terms of an associated Petersen graph. One applies such ideas to analyze RNA sequences of SARS-CoV-2 from multiple sources, by building samples of trees and running nonparametric statistics for intrinsic means on tree spaces with three and four leafs." Section 2 (p. 3): "$T_4$ as a stratified space has $15 = (2 \times 4 - 3)!!$ 2D quadrants glued according to tree identification rules (see Billera et. al. (2001)[6])." The source is a preprint; no published version is listed.

Hotz et al. prove their central limit theorem on open books. Example 1 (p. 2): "This space $\mathcal{T}_3$ is the open book $\mathcal{O}$ of dimension 1 with three leaves." Definition 1.1 (p. 5): "The open book $\mathcal{O}$ consists of $K \ge 3$ leaves $L_k$, for $k = 1, \dots, K$, each of dimension $d+1$ […]" Assumption 2.3 (p. 7): "Throughout this paper, assume the nondegeneracy condition $w_k = \mu(L_k^+) > 0$ for all $k \in \{1, \dots, K\}$." (display set inline). Theorem 5.7 (p. 17): "Let $\mu$ be a nondegenerate (2.3) probability distribution on the open book $\mathcal{O}$ with finite second moment (2.2)."

## Sources

- C. Shen, V. Patrangenaru and R. Moore, "A Phylogenetic Trees Analysis of SARS-CoV-2", arXiv:2106.06918 (2021), Section 3, Theorem 2 and Corollary 3 (p. 5), the abstract (p. 1) and Section 2 (p. 3), <https://doi.org/10.48550/arXiv.2106.06918>; read in the arXiv PDF.
- T. Hotz, S. Huckemann, H. Le, J. S. Marron, J. C. Mattingly, E. Miller, J. Nolen, M. Owen, V. Patrangenaru and S. Skwerer, "Sticky central limit theorems on open books", Ann. Appl. Probab. 23 (2013), 2238–2258, Proposition 5.6 and the partly sticky central limit theorem (a $p$-spider is an open book with a one-point spine); Example 1 (p. 2), Definition 1.1 (p. 5), Assumption 2.3 (p. 7) and Theorem 5.7 (p. 17), <https://doi.org/10.1214/12-AAP899>; read in arXiv:1202.4267v2, with that PDF's page numbers.
