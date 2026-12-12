# Menu-size-restricted revenue and the revenue approximation complexity

Fix $n \ge 1$ items and one risk-neutral additive buyer with values $v = (v_1, \dots, v_n) \in \mathbb{R}_+^n$. An outcome $e = (x; p) \in [0,1]^n \times \mathbb{R}_+$ allocates item $i$ with probability $x_i$ for a price $p \ge 0$, and gives the buyer utility $u_e(v) = \sum_i x_i v_i - p$.

A mechanism is a pair of Borel-measurable maps $x : \mathbb{R}_+^n \to [0,1]^n$ and $p : \mathbb{R}_+^n \to \mathbb{R}_+$. It is incentive compatible (IC) when every type $v$ weakly prefers its own outcome $(x(v); p(v))$ to the outcome $(x(w); p(w))$ of every other type $w$, and individually rational (IR) when $u_{(x(v); p(v))}(v) \ge 0$ for every $v$. For a probability distribution $F$ on $\mathbb{R}_+^n$, its revenue is $\mathbb{E}_{v \sim F}[p(v)] \in [0, \infty]$, and $\mathrm{Rev}(F)$ is the supremum of the revenues of all IC and IR mechanisms.

A finite menu is a finite set $M \subseteq [0,1]^n \times \mathbb{R}_+$ that contains the null entry $(\vec 0; 0)$; its size is its number of entries other than $(\vec 0; 0)$. Each type chooses an entry of $M$ that maximizes its utility, with ties broken in favor of a higher price, followed by any fixed ordering of the finite set if the price also ties. The selected payment has expected value $\mathrm{Rev}_M(F)$. For $C \in \mathbb{N}$, $\mathrm{Rev}_C(F)$ is the supremum of $\mathrm{Rev}_M(F)$ over finite menus of size at most $C$; for a real $C \ge 0$, $\mathrm{Rev}_C = \mathrm{Rev}_{\lfloor C \rfloor}$. Both $\mathrm{Rev}_C(F)$ and $\mathrm{Rev}(F)$ are suprema in $[0, \infty]$: they need not be attained, and they may be $\infty$. $\mathrm{Rev}_C(F)$ is nondecreasing in $C$ and at most $\mathrm{Rev}(F)$.

For $n \ge 1$ and $0 < \varepsilon < 1$, a menu size $C$ is enough for $n$ items and loss $\varepsilon$ when

$$\mathrm{Rev}_C(F_1 \times \dots \times F_n) \ge (1 - \varepsilon) \cdot \mathrm{Rev}(F_1 \times \dots \times F_n)$$

for all probability distributions $F_1, \dots, F_n$ on $\mathbb{R}_+$, with the convention $(1 - \varepsilon) \cdot \infty = \infty$. The item values are independent, and their supports may be unbounded. The revenue approximation complexity $C(n, \varepsilon)$ is the least real $C \ge 0$ that is enough for $n$ items and loss $\varepsilon$, when one exists; since $\mathrm{Rev}_C = \mathrm{Rev}_{\lfloor C \rfloor}$, it is then a natural number, and every larger menu size is enough too. To make the definition total without assuming the finiteness theorem, set $C(n,\varepsilon)=+\infty$ if no finite menu budget is enough. Thus the complexity takes values in $\mathbb{N}\cup\{+\infty\}$.

The source identifies a mechanism with its menu of outcomes (the taxation principle) and lets each type choose a utility-maximizing entry of highest price. For an infinite menu such an entry need not exist (the source's footnotes 12 and 14), which is why $\mathrm{Rev}$ is taken here over mechanisms given by measurable allocation and payment rules. The source shows that neither $\mathrm{Rev}_C(F)$ nor $\mathrm{Rev}(F)$ depends on how ties are broken (Appendix B.2).

## Remarks

For a finite menu the tie rule makes the choice Borel measurable: each entry's choice region is given by finitely many comparisons of affine utility functions, with price and the fixed ordering resolving ties. The buyer therefore has a measurable payment rule. Utility maximization makes truthful reporting optimal; the null entry gives individual rationality.

## Depends on

None.

## Proof depends on

None.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, Definitions 1.1, 1.2, 2.2, 2.3 and 2.4, footnotes 12, 13, 14 and 34, and Appendices B.1 and B.2; also arXiv:1604.06580v4. <https://arxiv.org/abs/1604.06580v4>
