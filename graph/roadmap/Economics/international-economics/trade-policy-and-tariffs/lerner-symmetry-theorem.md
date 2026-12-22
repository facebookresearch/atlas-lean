# Lerner symmetry theorem

An import tariff and an export tax at the same ad valorem rate have identical real effects. Precisely, in the [two-good economy with border taxes](two-good-border-tax-economy.md), with revenue returned lump sum, fix a rate $t\gt 0$. A production plan $y$, consumption bundle $c$, and world prices $(p^*_x,p^*_m)$ form an equilibrium under the import tariff at rate $t$ if and only if they form an equilibrium under the export tax at rate $t$. Domestic prices under the export tax are the tariff domestic prices scaled by $1/(1+t)$:

$$\Big(\frac{p^*_x}{1+t},\,p^*_m\Big)=\frac{1}{1+t}\big(p^*_x,\,(1+t)p^*_m\big),$$

so domestic relative prices, production, consumption, and trade flows coincide.

## Depends on

- [Two-good economy with border taxes](two-good-border-tax-economy.md)

## Proof

Fix world prices and an allocation $(y,c)$ satisfying balanced trade. Let $q=(p^*_x,(1+t)p^*_m)$ be the tariff domestic prices, with revenue $T=tp^*_m(c_m-y_m)$. The export-tax domestic prices are $q'=q/(1+t)$, with revenue $T'=\frac{t}{1+t}p^*_x(y_x-c_x)$. Balanced trade gives $p^*_x(y_x-c_x)=p^*_m(c_m-y_m)$, hence

$$T'=\frac{T}{1+t}.$$

- Producers: maximizing $q'\cdot y$ over $Y$ is the same problem as maximizing $q\cdot y$, since the objective is scaled by a positive constant.
- Consumers: the budget $q'\cdot c\le q'\cdot y+T'$ is the tariff budget $q\cdot c\le q\cdot y+T$ divided by $1+t$, so the budget sets and the optimal choices agree.
- Revenue: each regime's revenue condition holds at $(y,c)$ by the identity $T'=T/(1+t)$.
- Trade balance and foreign market clearing are stated at world prices and in terms of the trade flows $y-c$, which are the same in both regimes.

Every equilibrium condition in one regime is therefore equivalent to the corresponding condition in the other. $\blacksquare$

## Sources

- A. P. Lerner, *The Symmetry between Import and Export Taxes*, *Economica* 3(11):306–313, 1936, [doi:10.2307/2549223](https://doi.org/10.2307/2549223), for the original symmetry result; no section or page locator is given because the article was not read (not read; unverified).
- Arnaud Costinot and Iván Werning, *The Lerner Symmetry Theorem: Generalizations and Qualifications*, NBER Working Paper 23427, May 2017, [doi:10.3386/w23427](https://doi.org/10.3386/w23427), Section 2.2, Theorem 1 (a reform that scales every cross-border tax factor $1+t$ and $1+s$ of one country by a common $\eta\gt 0$, with lump-sum transfers adjusted, leaves the set of equilibrium allocations unchanged, proved by keeping that country's after-tax prices fixed and dividing the untaxed prices abroad by $\eta$), and Section 2.3 (Lerner's case: an import tariff $t$ replaced by an export tax with seller factor $1+s=1/(1+t)$, that is $\eta=1/(1+t)$, is neutral). Dividing every price in that construction by $1+t$ gives the description above, with world prices unchanged and domestic prices scaled by $1/(1+t)$.
- Arnaud Costinot and Iván Werning, *Lerner Symmetry: A Modern Treatment*, *American Economic Review: Insights* 1(1):13–26, 2019, [doi:10.1257/aeri.20170006](https://doi.org/10.1257/aeri.20170006), the published version of the working paper above; no locator is given because this version was not read (not read; unverified).
- Martín Uribe, *Lecture On The Optimal Tariff*, lecture note dated February 6, 2026, Columbia University, [columbia.edu](https://columbia.edu/~mu2166/optimal_tariff.pdf), Section 1: Definition 1 and Proposition 1 (Lerner symmetry), for a two-country economy with two goods, gross import and export taxes, revenue rebated lump sum, balanced trade, and world prices determined in equilibrium by the foreign economy, in which the equilibrium allocation and the domestic and world relative prices depend on the two taxes only through their product, so an import tariff and an export tax at the same rate give the same equilibrium.
