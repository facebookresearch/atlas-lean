# Rounding the cheap part of a menu

Let $n \ge 1$, $H > 0$, $E > 0$ and $0 < \varepsilon < 1$. Let $\mathrm{EU}^n_H \subseteq \mathbb{R}_+^n$ be the set of types with at most one value strictly greater than $H$, and let $F$ be a probability distribution on $\mathbb{R}_+^n$ with $F(\mathrm{EU}^n_H) = 1$; the values need not be independent. Let $(x, p)$ be an IC and IR mechanism whose outcomes $(x(v); p(v))$ with $p(v) > E$ form a finite set. Then there is a finite menu $M'$ such that:

- $\mathrm{Rev}_{M'}(F) \ge (1 - \varepsilon) \cdot \mathbb{E}_{v \sim F}[p(v)] - \varepsilon$;
- the entries of $M'$ of price greater than $(1 - \varepsilon) E$ are exactly the outcomes $(x(v); p(v))$ of the mechanism with $p(v) > E$, each with its price multiplied by $1 - \varepsilon$;
- $M'$ has at most

$$n \cdot \Big\lceil \frac{nH}{\varepsilon^2} + 1 \Big\rceil^{n-1} \cdot \Big\lceil \frac{n (1 - \varepsilon) E}{\varepsilon^2} + 1 \Big\rceil$$

entries other than $(\vec 0; 0)$ of price at most $(1 - \varepsilon) E$.

## Proof sketch

Let $X = \lceil nH/\varepsilon^2 \rceil$, $P = \lceil n(1-\varepsilon)E/\varepsilon^2 \rceil$, $\chi = 1/X \le \varepsilon^2/(nH)$ and $\psi = (1-\varepsilon)E/P \le \varepsilon^2/n$, and write $\lfloor r \rfloor_\delta$ for $r$ rounded down to a multiple of $\delta$. For each outcome $(x; q)$ of the mechanism with $q \le E$, offer the $n$ entries that keep $x_i$, round every other coordinate of $x$ down to the $\chi$-grid, and charge $\lfloor (1-\varepsilon) q \rfloor_\psi$; for each outcome with $q > E$, offer it at the price $(1-\varepsilon) q$. Adjoin the null entry and take the closure of this set, denoted by $M''$. Individual rationality ensures that the null entry offers no greater utility than the original truthful outcome.

A type $v \in \mathrm{EU}^n_H$ with outcome $(x; q)$ has a coordinate $i$ such that $v_k \le H$ for $k \ne i$. Its entry of $M''$ that keeps $x_i$ loses at most $(n-1) H \chi$ in value, so its utility exceeds that of every entry of $M''$ derived from an outcome of price $q' < q - \varepsilon$, by at least $\varepsilon(q - q') - \psi - (n-1)H\chi > \varepsilon^2 - \varepsilon^2 = 0$. This comparison also rules out a maximizing limit entry with price strictly below $(1-\varepsilon)(q-\varepsilon)-\psi$: its approximating entries eventually have price a fixed positive amount below that threshold, hence come from outcomes with $q'$ uniformly below $q-\varepsilon$. Their utility gap stays positive in the limit. Hence the type pays at least $(1-\varepsilon)(q - \varepsilon) - \psi \ge (1 - \varepsilon) q - \varepsilon$, which gives the revenue bound pointwise in the type and so for any choice of outcomes among utility maximizers.

Every entry of $M''$ of price at most $(1-\varepsilon)E$ is $(x_i, x_{-i}; r)$ with $(i, x_{-i}, r)$ in the finite set $L$ of grid points, of size $n (X+1)^{n-1} (P+1)$. For each such point keep only the entry with the largest $x_i$, which every type weakly prefers at the same price; $M'$ consists of these entries, the discounted expensive ones and $(\vec 0; 0)$, and every type pays in $M'$ what it pays in $M''$.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

None.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, Definition 2.5 and Lemma 2.5 with its proof (§2.6, pp. 295–296), stated there for nonnegative $H,E$ and every IC and IR mechanism, with “fewer than” in the count. This finite-menu specialization takes $H,E>0$, assumes finitely many outcomes priced above $E$, and uses the non-strict count. Also arXiv:1604.06580v4. <https://arxiv.org/abs/1604.06580v4>
