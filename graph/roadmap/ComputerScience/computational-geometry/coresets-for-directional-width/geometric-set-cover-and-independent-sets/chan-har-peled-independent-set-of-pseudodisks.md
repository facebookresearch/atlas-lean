# Chan–Har-Peled PTAS for independent set of pseudodisks

For a finite family of pseudodisks in the plane, local search with swaps of size O(1/ε²) finds a pairwise disjoint subfamily of at least (1 - ε) times the maximum size, and rounding a linear-programming relaxation gives a constant-factor approximation of the maximum total weight.

**Theorem (Chan and Har-Peled, 2012).** A finite family $\mathcal{F}$ of $n$ closed regions in $\mathbb{R}^2$ is a family of *pseudodisks* if each member is bounded by a Jordan curve, any two boundaries meet in at most two points, every common point of two boundaries is a proper crossing, and no point lies on three boundaries. A subfamily is *independent* if its members are pairwise disjoint (closed regions that touch are not disjoint); $\mathrm{opt}$ denotes the maximum size, or weight, of an independent subfamily. For an integer $b \ge 1$, an independent $\mathcal{L}$ is *$b$-locally optimal* if no larger independent family arises from $\mathcal{L}$ by deleting at most $b$ members and inserting at most $b + 1$ members of $\mathcal{F}$.

(i) There is an absolute constant $C$ such that if no member of $\mathcal{F}$ contains another, every $b$-locally optimal $\mathcal{L}$ has $|\mathcal{L}| \ge (1 - C/\sqrt{b})\, \mathrm{opt}$. Hence for $0 < \varepsilon < 1$, after replacing $\mathcal{F}$ by its inclusion-minimal members (one copy of each), which does not change $\mathrm{opt}$, local search with $b = \lceil C^2/\varepsilon^2 \rceil$ returns an independent family of size at least $(1 - \varepsilon)\, \mathrm{opt}$ using $n^{O(1/\varepsilon^2)}$ pairwise intersection tests and other operations.

(ii) For weights $w : \mathcal{F} \to (0, \infty)$, consider the linear program: maximize $\sum_f w_f x_f$ subject to $\sum_{f \ni p} x_f \le 1$ for every crossing point $p$ of two boundaries, $\sum_{g \supseteq f} x_g \le 1$ for every $f \in \mathcal{F}$, and $0 \le x_f \le 1$. Given an optimal solution $x$, a deterministic polynomial-time rounding returns an independent subfamily of weight at least $\kappa \cdot \mathrm{opt}$ for an absolute constant $\kappa > 0$; the source obtains a sufficiently good near-optimal $x$ with a randomized packing-LP solver, for $O(n^3)$ total time. The model allows unit-cost intersection tests, computation of the crossing points of two boundaries, and point-membership tests.

## Expansion

(i) Local search starts from $\emptyset$ and performs an improving exchange while one exists; each exchange raises the size, so there are at most $n$ of them, each found among $O(n^{b+1})$ candidate insertion sets, giving $O(n^{b+3})$ time. For the analysis let $\mathcal{S}$ be optimal and let $G$ be the intersection graph on $\mathcal{S} \cup \mathcal{L}$ (common members are isolated vertices). Without containments any two members $f, g$ have $f \setminus g$ connected and simply connected, so for an independent $\mathcal{I}$ not containing $f$ the core $f \setminus \bigcup \mathcal{I}$ is nonempty and simply connected; placing a vertex in each core and routing curves through boundary points draws $G$ in the plane. Frederickson's $r$-division of a planar graph gives a set $Z$ of $O(|G|/\sqrt{r})$ vertices and parts $V_i$ of size $O(r)$ with no edges between different parts and $O(r)$ neighbours in $Z$ each; with $r$ a small multiple of $b$, replacing the members of $\mathcal{L}$ in the closed neighbourhood of $V_i$ by $V_i \cap \mathcal{S}$ is an allowed exchange, so local optimality gives $|V_i \cap \mathcal{S}| \le |V_i \cap \mathcal{L}| + |N(V_i) \cap Z|$, and summing yields $|\mathcal{S}| \le |\mathcal{L}| + O((|\mathcal{S}| + |\mathcal{L}|)/\sqrt{b})$. Discarding non-minimal members preserves $\mathrm{opt}$ because each member of an independent family can be replaced by a minimal member inside it.

(ii) The constraints are valid for independent families: two intersecting pseudodisks, neither containing the other, have crossing boundaries, and the crossing points lie in both. The union of any $m \ge 3$ pseudodisks has at most $6m - 12$ boundary arcs, and a Clarkson–Shor sampling argument (include $f$ with probability $x_f/2$) shows $\sum x_f x_g$ over intersecting pairs inside any subfamily $\mathcal{H}$ is $O(\sum_{f \in \mathcal{H}} x_f)$. Order the members by repeatedly extracting one of minimum resistance (total $x$-value of the remaining members meeting it), then scan in reverse order, tentatively selecting $f$ with probability $x_f/\tau$ for a suitable constant $\tau$ and keeping it if it meets no kept member; each $f$ is kept with probability $\Omega(x_f)$, so the expected weight is $\Omega(\mathrm{opt})$, and the method of conditional expectations derandomizes it.

Key unstated prerequisites needed before this node is ready for formalization:

- Pseudodisks without containment are admissible: pairwise differences are connected and simply connected
- Planar $r$-divisions (Frederickson) and the exchange argument for local search
- The linear union complexity of pseudodisks and Clarkson–Shor sampling bounds
- Contention-resolution rounding of packing linear programs and derandomization by conditional expectations

## Depends on

- [Polynomial-time approximation schemes](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-ptas.md)

## Proof depends on

- [Polynomial-time approximation schemes](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-ptas.md)
- [The union of pseudodisks has linear complexity](../../minkowski-sums/the-union-of-pseudodisks-has-linear-complexity.md)

## Sources

- T. M. Chan and S. Har-Peled, "Approximation algorithms for maximum independent set of pseudo-disks", *Discrete & Computational Geometry* 48 (2012), 373–392, [https://doi.org/10.1007/s00454-012-9417-5](https://doi.org/10.1007/s00454-012-9417-5) (Section 3, local search for admissible regions, for (i); Section 4, LP rounding and its remarks on containment and derandomization, for (ii)).
- T. M. Chan and S. Har-Peled, "Approximation algorithms for maximum independent set of pseudo-disks", authors' full version, arXiv:1103.1431, [https://arxiv.org/abs/1103.1431](https://arxiv.org/abs/1103.1431) (Lemmas 3.3–3.5 and Theorem 3.6 for (i); LP (1), Lemma 4.1, Theorem 4.4 and Corollary 4.5 for (ii)).
