# Bounded menus approximate the optimal revenue

For every number of items $n \ge 1$ and every $0 < \varepsilon < 1$ there is a finite menu size $C = C(n, \varepsilon) \in \mathbb{N}$ such that, for all probability distributions $F_1, \dots, F_n$ on $\mathbb{R}_+$,

$$\mathrm{Rev}_C(F_1 \times \dots \times F_n) \ge (1 - \varepsilon) \cdot \mathrm{Rev}(F_1 \times \dots \times F_n),$$

with $(1 - \varepsilon) \cdot \infty = \infty$. Here $\mathrm{Rev}_C$ is the supremum of the expected revenue from one additive buyer over finite menus with at most $C$ entries other than the null entry, and $\mathrm{Rev}$ is the supremum over all IC and IR mechanisms. Equivalently, some menu size is enough for $n$ items and loss $\varepsilon$, so the revenue approximation complexity $C(n, \varepsilon)$ is finite. The size $C$ depends only on $n$ and $\varepsilon$: the item values are independent, and their distributions are arbitrary, with possibly unbounded supports and no moment assumption. The statement compares two suprema; neither needs to be attained, and both may be infinite.

For $n\ge 2$ the source also gives the quantitative bound $C(n, \varepsilon) \le (\log n / \varepsilon)^{O(n)}$ (Theorem 1.1, quantitative version, through its Lemma C.1); the steps listed below give $(n/\varepsilon)^{O(n)}$. Independence is used only in the first step. Without it the conclusion fails: for two items whose values may be correlated and unbounded, no finite menu size guarantees any fixed fraction of the optimal revenue (Hart and Nisan, as the source recalls in §2.9).

## Expansion

This node states a precise result. Its proof (the source's §2.3–§2.7) combines the steps below, of which only the last has a page; a good expansion adds a page for each of the others and links it under the dependency sections.

- Proof prerequisite: the product bound $\mathrm{Rev}(F \times G) \le 2(\mathrm{Rev}(F) + \mathrm{Rev}(G))$ for distributions $F$ on $\mathbb{R}_+^m$ and $G$ on $\mathbb{R}_+^k$ of independent blocks of values (Hart and Nisan; the source's Theorem 2.1). The two-item case with one value in each block is not enough here.
- Proof prerequisite, the source's Lemma 2.2: for $n \ge 2$, $0 < \varepsilon < 1$, $\max_i \mathrm{Rev}(F_i) \le R$ and $H \ge 2n(n-1)R/\varepsilon$, the product $F = F_1 \times \dots \times F_n$ gives positive probability to the set $\mathrm{EU}^n_H$ of types with at most one value above $H$. Conditioning $F$ on that set loses at most a factor $1 - \varepsilon$ of the optimal revenue, and a mechanism earning $a$ times the optimum of the conditioned law, for $0 < a \le 1$, earns at least $(1 - \varepsilon) a \cdot \mathrm{Rev}(F)$ from $F$. Its proof uses the product bound and the subdomain bound of the source's Sublemma 2.2.1.
- Proof prerequisite, the source's Lemma 2.3: for $n \ge 2$, $0 < \varepsilon < 1$, $H \ge 0$, a law on $\mathrm{EU}^n_H$ and $E = 4(n-1)H/\varepsilon^2$, every IC and IR mechanism can be replaced, losing a factor $1 - \varepsilon$, by an $E$-exclusive one, in which every outcome of price above $E$ allocates at most one item with positive probability.
- Proof prerequisite, the source's Lemma 2.4: for $n \ge 2$, $0 < \varepsilon < 1$, $H \ge 0$, a law on $\mathrm{EU}^n_H$ and $E \ge \max(nH + 2, ((n-1)H + 1)/\varepsilon)$, an $E$-exclusive IC and IR mechanism can be replaced, losing a factor $1 - \varepsilon$, by an $E$-exclusive one whose outcomes are some of its outcomes of price at most $E$ and at most $2n$ new ones. Its proof uses Myerson's analysis of one item.
- Proof prerequisite, the source's Lemma 2.5, which has a page: rounding the outcomes of price at most $E$ to finitely many.
- The combination of the source's §2.7. The cases $n = 1$ (Myerson's characterization), $\max_i \mathrm{Rev}(F_i) = 0$ and $\max_i \mathrm{Rev}(F_i) = \infty$ are separate. In the last, posted prices for one item alone, each a menu with one entry, have unbounded revenues, so $\mathrm{Rev}_1 = \infty$. Otherwise the currency is scaled so that the additive loss $\varepsilon$ of the rounding step is absorbed into the multiplicative loss.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

- [Rounding the cheap part of a menu](rounding-the-cheap-part-of-a-menu.md)

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, Theorem 1.1 (qualitative and quantitative versions), §2 and footnotes 11 and 31; also arXiv:1604.06580v4. <https://arxiv.org/abs/1604.06580v4>
