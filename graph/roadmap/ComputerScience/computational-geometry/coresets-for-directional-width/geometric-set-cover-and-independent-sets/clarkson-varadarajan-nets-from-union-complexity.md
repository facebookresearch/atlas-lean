# Clarkson–Varadarajan set cover via decompositions of the uncovered region

If the region left uncovered by any r objects decomposes into at most f(r) locally defined pieces, each determined by a bounded number of objects, then small ε-nets exist and points can be covered by O(f(OPT)) objects in randomized polynomial time, giving O(log log OPT)-factor covers by fat triangles.

**Theorem (Clarkson and Varadarajan, 2007).** Let $\mathcal{S}$ be a finite family of subsets (*objects*) of a set $U$ and $M \subseteq U$ a finite set of points. A *complete configuration system* of constant order $b \ge 1$ consists of a finite set $\Pi$ of configurations, each $\Delta \in \Pi$ having a region $\mathrm{reg}(\Delta) \subseteq U$, a defining set $D(\Delta) \subseteq \mathcal{S}$ with $|D(\Delta)| \le b$ and a conflict set $K(\Delta) \subseteq \mathcal{S} \setminus D(\Delta)$ containing every object that meets $\mathrm{reg}(\Delta)$ (and possibly further objects, for tie-breaking), with at most a constant number of configurations sharing a defining set, such that for every $H \subseteq \mathcal{S}$ the set $F_0(H) = \{\Delta : D(\Delta) \subseteq H,\ K(\Delta) \cap H = \emptyset\}$ satisfies $U \setminus \bigcup H \subseteq \bigcup_{\Delta \in F_0(H)} \mathrm{reg}(\Delta)$. Let $f : [0, \infty) \to [1, \infty)$ be nondecreasing with $f(x) \ge x$ for all $x \ge 0$ and $f(2x) \le \gamma f(x)$ for all $x \ge 1$, $\gamma$ a constant (so $f$ is defined, and at least $1$, also at $0$). Assume $|F_0(H)| \le f(|H|)$ for every $H \subseteq \mathcal{S}$, including $H = \emptyset$, and that $F_0(H)$ and the sets $K(\Delta)$ are computable in time polynomial in $|\mathcal{S}| + |M|$. For (ii) assume in addition that membership of a point of $M$ in an object of $\mathcal{S}$ can be tested in polynomial time (for instance, the incidence table between $M$ and $\mathcal{S}$ is part of the input), so that covers can be verified.

(i) For every $r$ with $2b \le r \le |\mathcal{S}|$ there is a $(1/r)$-net of size $O(f(r))$: a subfamily meeting every point of $U$ that lies in more than $|\mathcal{S}|/r$ objects; the same holds for multisets of objects, which encode positive integer weights.

(ii) If $M$ can be covered by $c \ge 1$ objects of $\mathcal{S}$, a Las Vegas algorithm computes a cover of $M$ by $O(f(c))$ objects in expected polynomial time; the constants depend on $b$, $\gamma$, $f(1)$ and the configuration-multiplicity constant.

(iii) Consequently, for a fixed $\delta > 0$ and a finite family of $\delta$-fat triangles in the plane (every angle at least $\delta$) covering a finite point set $M$, a cover by $O(c \log\log(c + 3))$ of the triangles is computable in randomized polynomial time, and by $O(c)$ of them if in addition the diameters of the triangles are within a constant factor of each other, where $c$ is the minimum cover size.

## Expansion

(i) This generalizes shallow cuttings. *Likely nets* (Lemma 2.1): for any subfamily $\mathcal{S}' \subseteq \mathcal{S}$ of size $n'$ and any real $t \ge 2$, a uniformly random $R \subseteq \mathcal{S}'$ of size $\min\{n', \lceil K t \log t \rceil\}$ has, with probability at least $1 - 1/t$, the property that every configuration $\Delta$ with $D(\Delta) \subseteq R$ and $K(\Delta) \cap R = \emptyset$ conflicts with at most $n'/t$ objects of $\mathcal{S}'$. The union bound is weighted by the probability that the defining set is sampled: a fixed configuration with $j \ge n'/t$ conflicts survives with probability at most $(|R|/n')^{|D(\Delta)|} (1 - 1/t)^{|R| - b}$, and as at most $O(n'^{\,i})$ configurations have a defining set of size $i \le b$, the total is $O\bigl(\sum_{i \le b} (K t \log t)^{i}\, t^{-K/2}\bigr) \le 1/t$ for a large constant $K$, with no dependence on $n'$ and so no $\log |\mathcal{S}|$ factor. If $n' \le \lceil K t \log t \rceil$ then $R = \mathcal{S}'$, and every configuration active for $R$ conflicts with no object of $\mathcal{S}'$, so the property holds with probability $1$. Now take a random $R' \subseteq \mathcal{S}$ of size $r$. Every point not covered by $R'$ lies in the region of some $\Delta \in F_0(R')$. For each such $\Delta$ conflicting with $j' |\mathcal{S}|/r$ objects with $j' > 1$, put $t' = \max\{2, j'\}$ and add a likely $(1/t')$-net $R_\Delta$ of the subfamily $K(\Delta)$ of objects conflicting with $\Delta$: a random subset of $K(\Delta)$ of size $\min\{|K(\Delta)|, \lceil K t' \log t' \rceil\}$, which is $O(j' \log(2 j'))$ uniformly for all $j' > 1$, including $j'$ close to $1$, where the lemma's hypothesis $t \ge 2$ would otherwise fail. What it must hit: a point of $\mathrm{reg}(\Delta)$ lying in more than $|\mathcal{S}|/r$ objects lies only in objects of $K(\Delta)$, hence in more than a $1/j'$ fraction of $K(\Delta)$; if it is not covered by $R_\Delta$ it lies, by completeness of the system restricted to $K(\Delta)$, in a region of a configuration that is active for $R_\Delta$ and conflicts with at most $|K(\Delta)|/t' \le |K(\Delta)|/j' = |\mathcal{S}|/r$ objects of $K(\Delta)$, which contradicts the count. The union is therefore a $(1/r)$-net, and the Clarkson–Shor bound on the expected number of configurations of $F_0(R')$ with a given conflict size, together with $f(2x) \le \gamma f(x)$, bounds the expected size by $O(f(r))$. Multisets are handled by letting at most one copy of an object help define a region.

(ii) and (iii). Feed the net finder of (i), applied to the multiset of objects given by the current weights, into the Brönnimann–Goodrich reweighting algorithm for the dual hitting-set problem (points of $M$ as ranges); nets with $r < 2b$ are replaced by $(1/(2b))$-nets and nets with $r$ above the multiset size by the whole family, so $s(r) = O(f(\max\{r, 2b\}))$ using $f(x) \ge x$, and the returned cover of size at most $s(4c)$ is $O(f(c))$ by the doubling condition, and every intermediate net is verified using the membership test assumed in (ii), so the output is always a cover. For (iii) take as regions the trapezoids of the vertical decomposition of the complement of the union of $H$, each defined by $O(1)$ triangles; the union of $m$ $\delta$-fat triangles has complexity $O(m \log\log m)$, and $O(m)$ for triangles of similar size (Matoušek, Pach, Sharir, Sifrony and Welzl), and the number of trapezoids is linear in that complexity plus $m$.

Key unstated prerequisites needed before this node is ready for formalization:

- Configuration spaces: defining sets, conflict sets, active configurations, and Clarkson–Shor bounds on configurations with small conflict size
- Likely $\varepsilon$-nets from random samples via a union bound over configurations
- The Brönnimann–Goodrich reduction from set cover to weighted $\varepsilon$-nets
- Union complexity $O(m \log\log m)$ of fat triangles and vertical (trapezoidal) decompositions of the complement of a union

## Depends on

- [Configuration space](../../randomized-incremental-construction/configuration-space.md)
- [ε-net and ε-sample of a range space](../../epsilon-nets-and-epsilon-samples/epsilon-net.md)
- [Brönnimann–Goodrich set cover via ε-nets](bronnimann-goodrich-set-cover-via-epsilon-nets.md)

## Proof depends on

- [Configuration space](../../randomized-incremental-construction/configuration-space.md)
- [ε-net and ε-sample of a range space](../../epsilon-nets-and-epsilon-samples/epsilon-net.md)
- [Brönnimann–Goodrich set cover via ε-nets](bronnimann-goodrich-set-cover-via-epsilon-nets.md)
- [A random sample of logarithmic size is an ε-net](../../epsilon-nets-and-epsilon-samples/a-random-sample-of-logarithmic-size-is-an-epsilon-net.md)

## Sources

- K. L. Clarkson and K. Varadarajan, "Improved approximation algorithms for geometric set cover", *Discrete & Computational Geometry* 37 (2007), 43–58, [https://doi.org/10.1007/s00454-006-1273-8](https://doi.org/10.1007/s00454-006-1273-8) (Section 2: likely ε-nets, the small-net theorem from small 0-region sets, and the cover theorem; Section 3.1: covering by fat triangles).
- K. L. Clarkson and K. Varadarajan, "Improved approximation algorithms for geometric set cover", authors' full version, arXiv:cs/0501045, [https://arxiv.org/abs/cs/0501045](https://arxiv.org/abs/cs/0501045) (Lemma 2.1, Theorems 2.2 and 2.3, and Theorem 3.1).
