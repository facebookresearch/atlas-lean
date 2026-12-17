# Error rates for variant families of trait hypotheses

**Setting.** For natural numbers $M$ and $P$, the hypotheses are the pairs $(i, t)$ of a variant $i \in \{0, \dots, M-1\}$ and a trait $t \in \{0, \dots, P-1\}$, pooled into $MP$ hypotheses; the variant family of $i$ is $\{(i, t) : t < P\}$. For a set $A$ of pairs, its slice in family $i$ is $A_i = \{t : (i, t) \in A\}$. For a set $H$ of true nulls and a set $R$ of rejections (of pairs, or of traits within one family, or of variants), the [false discovery proportion](../../../../Probability/hypothesis-testing/valid-p-values-and-false-discovery-proportion/false-discovery-proportion.md) is $\mathrm{FDP}(H, R) = |R \cap H| / \max\{|R|, 1\}$. Given the set $H_0$ of true trait nulls, the true variant global nulls are the variants $i$ with $(H_0)_i = \{0, \dots, P-1\}$; write $V(H_0)$ for their set. The discovered families of a set $R$ of pairs are the variants $i$ with $R_i \ne \emptyset$; write $D(R)$ for their set.

**Definitions.** Let $\mu$ be a measure on the vectors $p \in \mathbb{R}^{MP}$ of P-values, and let $R(p)$ be a set of rejected pairs, $R_v(p)$ a set of rejected variant global nulls and $\mathcal S(p)$ a set of selected families, each chosen from $p$. Then

$$\mathrm{gFDR} = \int \mathrm{FDP}(H_0, R(p))\, d\mu(p), \qquad \mathrm{aFDR} = \frac1M \sum_{i=0}^{M-1} \int \mathrm{FDP}\big((H_0)_i, R(p)_i\big)\, d\mu(p), \qquad \mathrm{vFDR} = \int \mathrm{FDP}\big(V(H_0), R_v(p)\big)\, d\mu(p),$$

$$\mathrm{sFDR} = \int \frac{1}{\max\{|\mathcal S(p)|, 1\}} \sum_{i \in \mathcal S(p)} \mathrm{FDP}\big((H_0)_i, R(p)_i\big)\, d\mu(p).$$

**Statement.** Let $M = 5$ and $P = 8$, let $p_0 \in \mathbb{R}^{40}$, and let $H_0$ and $R_0$ be sets of pairs such that $|R_0| = 10$, $|R_0 \cap H_0| = 2$, $D(R_0) = \{0, 1, 2\}$, exactly one of the variants $0, 1, 2$ lies in $V(H_0)$, the family slices of $R_0$ have sizes $|(R_0)_i| = 3, 1, 6, 0, 0$ and $|(R_0)_i \cap (H_0)_i| = 0, 1, 1, 0, 0$ for $i = 0, 1, 2, 3, 4$. Take $\mu$ to be the point mass at $p_0$ and the constant decisions $R(p) = R_0$ and $R_v(p) = \mathcal S(p) = D(R_0)$. Then $\mathrm{gFDR} = 1/5$, $\mathrm{vFDR} = 1/3$, $\mathrm{aFDR} = 7/30$ and $\mathrm{sFDR} = 7/18$.

## Sources

- C. B. Peterson, M. Bogomolov, Y. Benjamini, C. Sabatti, "Many phenotypes without many false discoveries: error controlling strategies for multitrait association studies", Genetic Epidemiology 40 (2016) 45–56, section "Global Error Measures for Structured Hypotheses", Tables 1–2 and Figure 1, <https://doi.org/10.1002/gepi.21942>, PMCID PMC4738479.
