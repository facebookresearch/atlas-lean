# Budish: existence of approximate competitive equilibrium from equal incomes

In combinatorial assignment with arbitrary strict preferences over bundles, for every budget spread there are prices, nearly equal budgets and demanded bundles whose market-clearing error is at most a bound independent of the number of agents; small budget spreads also bound envy by a single good and guarantee an (N+1)-maximin share.

**Theorem (Budish, 2011).** An economy has a finite set $S$ of $N$ agents, a finite set $C$ of $M$ object types with integer capacities $q_j\ge1$, and for each agent $i$ a set $\Psi_i\subseteq 2^C$ of permissible bundles (each bundle contains at most one copy of each object) and a strict preference $\succsim_i$ over all of $2^C$ under which the empty bundle is preferred to every bundle outside $\Psi_i$. Allocations $x^*=(x_i^*)$, budgets $b^*$ and prices $p^*\in\mathbb R^M_{\ge0}$ form an $(\alpha,\beta)$-approximate competitive equilibrium from equal incomes ($(\alpha,\beta)$-CEEI) if (i) each $x_i^*$ is $i$'s most preferred bundle among $\{x\in 2^C:p^*\cdot x\le b_i^*\}$; (ii) $\|z^*\|_2\le\alpha$, where $z_j=\sum_i x_{ij}-q_j$ if $p_j>0$ and $z_j=\max\{\sum_i x_{ij}-q_j,0\}$ if $p_j=0$; and (iii) $1\le\min_i b_i^*\le\max_i b_i^*\le1+\beta$. Such an allocation need not be feasible: condition (ii) allows oversubscribed objects, so it is an approximate assignment. Let $k$ be the largest size of a permissible bundle and $\sigma=\min\{2k,M\}$.

1. For every $\beta>0$ there is a $(\sqrt{\sigma M}/2,\beta)$-CEEI. Moreover, for every target vector $b'$ with $1\le\min_i b_i'\le\max_i b_i'\le1+\beta$ and every $\varepsilon>0$ there is one whose budgets satisfy $|b_i^*-b_i'|<\varepsilon$ for all $i$. For every $\delta>0$ and every such target vector, one can in addition require $p^*\in P(\delta,b^*)$, where $P(\delta,b)=\{p\in[0,\max_i b_i]^M:\sum_j p_jq_j\le(1+\delta)\sum_i b_i\}$.
2. Agent $i$'s $(N+1)$-maximin share is the $\succsim_i$-maximum, over all $(x_1,\dots,x_{N+1})\in(2^C)^{N+1}$ with $\sum_l x_{lj}\le q_j$ for every $j$, of the $\succsim_i$-minimum of $x_1,\dots,x_{N+1}$. If $(x^*,b^*,p^*)$ is an $(\alpha,\beta)$-CEEI with $p^*\in P(\delta,b^*)$ for some $\delta\ge0$ and $\beta<(1-\delta N)/(N(1+\delta))$, then every agent weakly prefers $x_i^*$ to her $(N+1)$-maximin share.
3. If $k\ge2$ and $(x^*,b^*,p^*)$ is an $(\alpha,\beta)$-CEEI with $\beta\le1/(k-1)$, then $x^*$ satisfies envy bounded by a single good: for all agents $i,i'$, either $x_i^*\succsim_i x_{i'}^*$ or there is an object $j\in x_{i'}^*$ with $x_i^*\succsim_i x_{i'}^*\setminus\{j\}$. The comparison bundles $x_{i'}^*\setminus\{j\}$ are ranked by $\succsim_i$ on $2^C$ whether or not they are permissible for $i$.

## Expansion

Existence starts by giving agents distinct budgets near the targets and small agent-specific taxes on bundles, chosen so that the budget hyperplanes $\{p:p\cdot x=b_i\}$ are in general position, with at most $M$ of them through any price vector. The tâtonnement map $f(p)=p+z(p)$ on an enlarged compact price box is convexified to $F(p)=\mathrm{co}\{y:\exists p^w\to p,\ p^w\ne p,\ f(p^w)\to y\}$, which is upper hemicontinuous, and Kakutani's theorem gives $p^*\in F(p^*)$. Near $p^*$, demand depends only on which side of the at most $M$ hyperplanes through $p^*$ the price lies, so the demands nearby are $z(p^*)+\sum_l a_lv_l$ with $a\in\{0,1\}^L$ and change-in-demand vectors $v_l\in\{-1,0,1\}^M$ with at most $\sigma$ nonzero entries. Perfect clearing lies in the convex hull of these points, and every point of that hull is within $\sqrt{\sigma M}/2$ of one of them, the extreme case being an $M$-dimensional cube of side $\sqrt\sigma$ (half its diagonal); a price close to $p^*$ realizing a nearest point gives the claim. For part 2, the conditions on $\delta$ and $\beta$ make each agent's budget at least $1/(N+1)$ of the cost of the endowment at $p^*$, so she can afford the cheapest bundle of any feasible $(N+1)$-tuple, and she weakly prefers $x_i^*$ to it and hence to the worst bundle of the tuple. For part 3, if agent $i$ envied $x_{i'}^*$ beyond a single object, she could afford none of the $k'\le k$ bundles obtained by deleting one object from it; summing these $k'$ inequalities gives $(k'-1)p^*\cdot x_{i'}^*>k'b_i^*$, which together with $p^*\cdot x_{i'}^*\le b_{i'}^*\le(1+\beta)b_i^*$ contradicts $\beta\le1/(k-1)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Kakutani's fixed-point theorem and upper hemicontinuity of convexified correspondences
- genericity (general-position) perturbations of budgets and taxes, with at most $M$ budget hyperplanes through any price
- the geometric bound: for $L\le M$ vectors $v_l\in\{-1,0,1\}^M$ with at most $\sigma$ nonzero entries, every point of the convex hull of $\{z+\sum_l a_lv_l:a\in\{0,1\}^L\}$ is within $\sqrt{\sigma M}/2$ of one of these points
- preferences over all of $2^C$, permissible sets, and the ordinal maximin-share benchmark

## Depends on

None.

## Proof depends on

- [Kakutani fixed-point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Sources

- Eric Budish, "The combinatorial assignment problem: approximate competitive equilibrium from equal incomes", Journal of Political Economy 119(6), 2011, pp. 1061–1103, [https://doi.org/10.1086/664613](https://doi.org/10.1086/664613) (Section II for the model; Section III with Definition 1, Theorem 1 and its proof sketch; Section IV with Definitions 2–5, Lemma 1 and Theorems 2 and 3).
