# Generic periodicity of piecewise contractions

This page is about discrete dynamical systems given by piecewise continuous maps of a compact ball. Each map contracts on each of its continuity pieces and sends different pieces to disjoint sets. The question is what the long-run behaviour of such a map typically is, for an open and dense set of such maps.

**Abstract setting (Section 3, Definitions 3.1–3.2 and 3.10–3.12).** Let $B \subset \mathbb{R}^n$ be a compact set homeomorphic to a compact $(n-1)$-ball. Equip it with a finite partition $\mathcal{P} = \{B_1, \dots, B_m\}$, $B = B_1 \cup \dots \cup B_m$, into compact nonempty sets $B_i$. Each $B_i$ is homeomorphic to a compact $(n-1)$-ball, and the $B_i$ have pairwise disjoint interiors. Let $F : B \to B$ be a **piecewise continuous** map given by a finite family of homeomorphisms $f_i : B_i \to f_i(B_i) \subset B$ onto pairwise disjoint images. $F$ is multi-defined on the separation line $S = \bigcup_{i \ne j} B_i \cap B_j$, and the pairwise-disjoint-images condition $f_i(B_i) \cap f_j(B_j) = \emptyset$ for $i \ne j$ is the **separation property**. Call $F$ **locally contractive** if there are a metric $\mathrm{dist}$ on $B$ and a constant $0 < \lambda < 1$, a uniform contraction rate $\lambda_F$ of $F$, with $\mathrm{dist}(f_i(V), f_i(W)) \le \lambda\,\mathrm{dist}(V,W)$ for all $V, W \in B_i$ and all $i$.

Equip the space of such maps with the topology of Definitions 3.10–3.12. Fix $\varepsilon > 0$. Let $G = \{g_i : A_i \to B\}_{1 \le i \le m}$ be a map of the same kind on a partition $\mathcal{Q} = \{A_1, \dots, A_m\}$ with the same number of pieces. Then $G$ is an $\varepsilon$-perturbation of $F$ if three conditions hold:

- $\max_i \max_{x \in B_i \cap A_i} \mathrm{dist}(g_i(x), f_i(x)) < \varepsilon$.
- $|\lambda_F - \lambda_G| < \varepsilon$.
- $d(\mathcal{P}, \mathcal{Q}) < \varepsilon$, where $d(\mathcal{P}, \mathcal{Q})$ is the maximum Hausdorff distance between corresponding pieces $B_i$ and $A_i$.

A property holds **generically** if it holds for an open and dense set of maps in this topology. A point $x$ is periodic of period $p$ if $p \ge 1$ is the first integer with $x \in F^p(x)$. $F$ is **eventually periodic with persistent limit cycles** if every orbit converges to one of finitely many periodic orbits, its limit cycles, and these persist under small perturbations of $F$. Persistence means this: for every $\varepsilon^* > 0$ there is $\varepsilon > 0$ such that every $\varepsilon$-perturbation of $F$ has the same number of limit cycles, with the same periods, each at Hausdorff distance less than $\varepsilon^*$ from a limit cycle of $F$.

**Theorem.** In the setting above, let $F$ be a locally contractive piecewise continuous map with the separation property. Then, generically (for an open and dense set of such maps in the topology of Definitions 3.10–3.12), $F$ is eventually periodic with a finite number of persistent limit cycles.

## Proof sketch

Contraction on each piece squeezes every orbit segment that stays in one sequence of pieces, so orbits can only be complicated by repeatedly hitting the discontinuity set. The separation property means the images of the pieces are disjoint compact sets, and generically the atoms $F^k(B_{i_1}) \cap \dots$ eventually avoid the discontinuity boundaries. Once they do, each surviving atom is mapped into itself by some iterate, which is a contraction there and has a unique attracting periodic point.

## Sources

- E. Catsigeras, A. Rovella and R. Budelli, "Contractive piecewise continuous maps modeling networks of inhibitory neurons", *International Journal of Pure and Applied Mathematics* 61(4) (2010), 381–407. Preprint version: arXiv:0805.2695 (2008), Theorem 4.1, <https://doi.org/10.48550/arXiv.0805.2695>.
