# Optimal private halfspace counting via discrepancy

Muthukrishnan and Nikolov proved that differentially private halfspace range counting in fixed dimension needs average squared error $n^{1-1/d}$ on hard point sets, via a discrepancy-based reconstruction attack, and gave a matching mechanism.

**Theorem (Muthukrishnan–Nikolov, 2012).** Fix a dimension $d \ge 2$. For a set $P \subset \mathbb{R}^d$ of $n$ points, a database is a vector $x \in \{0,1\}^P$, two databases are neighbouring when $\lVert x - x' \rVert_1 \le 1$, and for each halfspace $R$ the count is $R(x) = \sum_{p \in P \cap R} x_p$; let $\mathcal{R}$ be the set of distinct subsets of $P$ cut out by halfspaces. The average squared error of an answer vector $(a_R)_{R \in \mathcal{R}}$ is $\frac{1}{\lvert \mathcal{R} \rvert} \sum_{R \in \mathcal{R}} (a_R - R(x))^2$, the uniform average over $\mathcal{R}$.

(a) Lower bound: for every constant $\beta_0 \in (0, 1]$ there are constants $\varepsilon_0, \delta_0 > 0$, depending only on $\beta_0$ and $d$, with the following property. Let $\mathcal{M}$ be a mechanism that, for every $n$-point set $P \subset \mathbb{R}^d$ and every database $x \in \{0,1\}^P$, with probability at least $\beta_0$ outputs answers with average squared error $o(n^{1-1/d})$. Then for every $\varepsilon \le \varepsilon_0$ and $\delta \le \delta_0$ there are $n$ and an $n$-point set $P$ on which $\mathcal{M}$ is not $(\varepsilon, \delta)$-differentially private. Some smallness of $\delta$ relative to $\beta_0$ is necessary: releasing the exact answers with probability $3/4$, and a fixed vector otherwise, is $(0, 3/4)$-differentially private. The hard point sets are those whose halfspace range space has $\ell_2$-hereditary discrepancy of order $n^{1/2 - 1/(2d)}$; for special configurations, such as collinear points, much smaller error is possible.

(b) Upper bound: for every $\varepsilon > 0$ and $0 < \delta < 1$ there is an $(O(\varepsilon \sqrt{\ln(1/\delta)}), \delta)$-differentially private mechanism that, for every $n$-point $P \subset \mathbb{R}^d$ and every database $x \in \{0,1\}^P$, has expected average squared error $O(n^{1-1/d}/\varepsilon^2)$ and, with probability at least $1 - \beta$, worst-case squared error $O(n^{1-1/d} \log(n/\beta)/\varepsilon^2)$.

## Expansion

The lower bound rests on a reconstruction principle: if an answer vector is within half of $\mathrm{disc}_{2,\alpha}(A)$ of $A x$ in $\ell_2$, where $\mathrm{disc}_{2,\alpha}(A) = \min\{\lVert A z \rVert_2 : z \in \{0, \pm 1\}^n, \lVert z \rVert_1 \ge \alpha n\}$, then any $x' \in \{0,1\}^n$ consistent with the answers is within $\ell_1$ distance $\alpha n$ of $x$, and recovering all but an $\alpha$ fraction of a database with probability at least $\beta_0$ contradicts $(\varepsilon, \delta)$-privacy whenever $\varepsilon$ and $\delta$ are below constants depending on $\alpha$ and $\beta_0$ (a uniformly random database cannot be recovered with that accuracy and probability by a mechanism whose output barely depends on each bit). Passing to subsets of points gives the hereditary version, and known lower bounds on the hereditary discrepancy of halfspaces (Alexander, Chazelle–Matoušek–Sharir) supply point sets where this quantity, normalized by $\sqrt{\lvert \mathcal{R} \rvert}$, is of order $n^{1/2 - 1/(2d)}$. The mechanism uses a recursive decomposition based on spanning trees with low crossing number, adding Laplace noise to the counts of a hierarchy of canonical sets and combining privacy losses with the advanced composition lemma.

Key unstated prerequisites needed before this node is ready for formalization:

- Range spaces induced by halfspaces, their shatter functions, and the hereditary $\ell_2$ discrepancy $\mathrm{herdisc}_{2,\alpha}$.
- The reconstruction lemma turning accurate answers into near-complete recovery, and its incompatibility with $(\varepsilon, \delta)$-privacy.
- Spanning trees with low crossing number (Chazelle–Welzl) and the advanced composition lemma.

## Depends on

- [Differential privacy](../differential-privacy/differentially-private.md)

## Proof depends on

- [Dinur–Nissim reconstruction attack](../differential-privacy/dinurnissim-reconstruction-attack.md)
- [Differential privacy](../differential-privacy/differentially-private.md)

## Sources

- S. Muthukrishnan and A. Nikolov, "Optimal private halfspace counting via discrepancy", Proc. 44th ACM STOC (2012), 1285–1292, [https://doi.org/10.1145/2213977.2214090](https://doi.org/10.1145/2213977.2214090) (Theorem 1, Corollary 1 and Theorem 2 (lower bound), Theorems 6–7 (mechanism), with Definition 3 for $\mathrm{disc}_{p,\alpha}$, numbered as in the full version).
