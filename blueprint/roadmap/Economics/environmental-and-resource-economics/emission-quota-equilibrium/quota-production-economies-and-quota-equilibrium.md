# Quota production economies and quota equilibrium

There are `$\ell$` commodities, of which the first `$k \le \ell$` are _regulated_ (net emissions of pollutants). Prices range over `$\Delta = \{p \in \mathbb{R}^\ell : \sum_{i=1}^\ell |p_i| = 1\}$`, so negative prices are allowed. For `$v \in \mathbb{R}^\ell$`, `$\mathrm{proj}_k v$` is its first `$k$` coordinates, and for `$m \in \mathbb{R}^k$`, `$E(m) \in \mathbb{R}^\ell$` extends `$m$` by zeros.

An _own-consumption preference_ is a pair `$(X, \succ)$` with `$X \subseteq \mathbb{R}^\ell_{\ge 0}$` closed and convex and `$\succ$` a continuous, irreflexive and acyclic relation on `$X$` (continuous: if `$a \succ b$`, then `$a' \succ b'$` for all `$a'$`, `$b'$` in some relatively open neighbourhoods of `$a$` and `$b$`). It is _convex_ if every upper set `$\{y : y \succ x\}$` is convex. Completeness and transitivity are not required.

A _quota production economy_ consists of:

1. a finite set `$\Omega$` of agents, each with a nonempty closed convex consumption set `$X_\omega \subseteq \mathbb{R}^\ell_{\ge 0}$`; allocations form `$A = \prod_\omega X_\omega$`;
2. a finite set `$J$` of firms: a government firm `$0$` with production set `$Y_0 = \{0\}$` and private firms `$j$` with nonempty production sets `$Y_j \subseteq \mathbb{R}^\ell$`; `$Y = \prod_j Y_j$`;
3. for each agent a preference map `$P_\omega : A_{-\omega} \times Y \times \Delta \to$` own-consumption preferences on `$X_\omega$`, continuous, induced by a global preference on `$A \times Y \times \Delta$`, so that other agents' consumption, production and prices may enter (externalities);
4. shares `$\theta_{\omega j} \ge 0$` with `$\sum_\omega \theta_{\omega j} = 1$` for each firm; the government chooses the shares of firm `$0$`;
5. endowments `$e(\omega) \in \mathbb{R}^\ell_{\ge 0}$`;
6. quotas: `$m(j) \in \mathbb{R}^k_{\le 0}$` is the negative of firm `$j$`'s emission quota, `$m = \sum_j m(j)$`, and the _quota-compliance region_ is `$Z(m) = \{m\} \times \prod_{k < n \le \ell} Z(m)_n$` with each `$Z(m)_n$` equal to `$\{0\}$` or `$\mathbb{R}_{\le 0}$`.

Cap-and-trade is the case where the government firm's quota is `$0$`; a _global quota economy_ is the case where every private firm's quota is `$0$`.

At prices `$p$` and production `$y$`, firm `$j$`'s profit is `$p \cdot y(j) + \mathrm{proj}_k(p) \cdot m(j)$`, and its supply set is `$S_j(p) = \arg\max_{z \in Y_j} p \cdot z$`. Agent `$\omega$`'s quota budget set is

$$
B_\omega(y, p) = \Big\{ z \in X_\omega : p \cdot z \le p \cdot e(\omega) + \sum_{j \in J} \theta_{\omega j}\big(p \cdot y(j) + \mathrm{proj}_k(p) \cdot m(j)\big) \Big\},
$$

and the demand set `$D_\omega(x, y, p)$` consists of the `$z \in B_\omega(y, p)$` such that no `$v \in B_\omega(y, p)$` is strictly preferred to `$z$` under `$P_\omega(x_{-\omega}, y, p)$`.

A _quota equilibrium_ is `$(\bar x, \bar y, \bar p) \in A \times Y \times \Delta$` with `$\bar x(\omega) \in D_\omega(\bar x, \bar y, \bar p)$` for every agent, `$\bar y(j) \in S_j(\bar p)$` for every firm, and

$$
\sum_\omega \bar x(\omega) - \sum_\omega e(\omega) - \sum_j \bar y(j) \in Z(m).
$$

In particular, total net emissions of the regulated commodities equal the total quota.

The _associated unregulated economy_ `$E'$` of a quota production economy `$E$` has the same commodities, agents, endowments, consumption sets, preference maps, firms and shareholdings, but no regulated commodities. Its compliance region is `$Z = \mathbb{R}^k_{\le 0} \times \prod_{k < n \le \ell} Z(m)_n$`, so the first `$k$` commodities may be freely disposed. In `$E'$`, agent `$\omega$`'s budget set is

$$
\{z \in X_\omega : p\cdot z \le p\cdot e(\omega) + \sum_j\theta_{\omega j}\, p\cdot y(j)\},
$$

and demand sets are defined from it as above. A _`$Z$`__-compliant equilibrium of_ _`$E'$`_ is `$(\bar x, \bar y, \bar p) \in A \times Y \times \Delta$` with each `$\bar x(\omega)$` in agent `$\omega$`'s demand set, each `$\bar y(j) \in S_j(\bar p)$`, and

$$
\sum_\omega\bar x(\omega) - \sum_\omega e(\omega) - \sum_j\bar y(j) \in Z.
$$

## Sources

- R. M. Anderson and H. Duanmu, "Cap-and-trade and carbon tax meet Arrow–Debreu", *Econometrica* 93(2):357–393, 2025, <https://doi.org/10.3982/ECTA22923>; published version served by the Econometric Society: Section 3, Definitions 3.1, 3.2, 3.4, 3.5 and 3.6, Remark 3.3, the quota budget, demand and supply sets.
