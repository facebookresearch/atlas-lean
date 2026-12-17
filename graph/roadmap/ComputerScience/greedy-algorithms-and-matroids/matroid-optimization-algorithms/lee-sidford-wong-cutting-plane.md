# Lee–Sidford–Wong cutting plane method and SFM

Lee, Sidford and Wong gave a faster cutting plane method and used it to minimize submodular functions with $O(n^{2}\log(nM))$ evaluations in weakly polynomial time and with $O(n^{3}\log^{2} n)$ evaluations in strongly polynomial time, improving earlier bounds by large polynomial factors.

**Theorem (Lee, Sidford and Wong, 2015).** Let $V$ be a finite set with $n = |V| \ge 2$ elements and $f \colon 2^{V} \to \mathbb{Z}$ a submodular function, $f(A \cup B) + f(A \cap B) \le f(A) + f(B)$, accessed through an evaluation oracle that returns $f(S)$ in time $\mathrm{EO}$; let $M \ge 1$ bound $|f(S)|$ for all $S \subseteq V$. There are randomized algorithms that output a set $S^{\ast} \subseteq V$ with $f(S^{\ast}) = \min_{S \subseteq V} f(S)$ and whose expected running times are

$$
O\bigl(n^{2} \log(nM) \cdot \mathrm{EO} + n^{3} \log^{O(1)}(nM)\bigr)
$$

(weakly polynomial) and, independently of $M$,

$$
O\bigl(n^{3} \log^{2} n \cdot \mathrm{EO} + n^{4} \log^{O(1)} n\bigr)
$$

(strongly polynomial). The underlying cutting plane method, given a separation oracle for a convex set $K \subseteq \mathbb{R}^{n}$ contained in a box of radius $R$ and $\varepsilon > 0$, finds a point of $K$ or proves that $K$ contains no ball of radius $\varepsilon$, using an expected $O(n \log(nR/\varepsilon))$ oracle calls and $O(n^{3} \log^{O(1)}(nR/\varepsilon))$ additional time.

## Expansion

The cutting plane method maintains a hybrid barrier combining volumetric and logarithmic barriers over the current polytope of cuts, moves a central point with a few Newton-type steps per cut, and removes constraints whose leverage scores become small; randomized sampling and fast linear algebra keep the amortized work per cut at $\tilde{O}(n^{2})$ while each cut shrinks a potential by a constant amount. For submodular minimization, the Lovász extension $\hat f$ is convex and piecewise linear, its minimum over $[0,1]^{n}$ equals $\min_S f(S)$, and a subgradient at any point is computed by sorting the coordinates and making $n$ evaluations (Edmonds' greedy algorithm), which yields a separation oracle; the integrality of $f$ lets $\varepsilon = 1/\mathrm{poly}(nM)$ suffice. The strongly polynomial bound combines the cutting plane method with combinatorial arguments that, after each $O(n \log n)$ cuts, identify a new element forced into or out of all minimizers or a new implication between elements, so that $O(n)$ rounds suffice.

A formalization needs the convexity and minimization properties of the Lovász extension, the greedy subgradient oracle, the guarantees of the cutting plane method, and the rounding and element-fixing arguments that turn approximate continuous minimizers into exact set minimizers.

Key unstated prerequisites needed before this node is ready for formalization:

- The Lovász extension of $f$ is convex exactly when $f$ is submodular, and its minimum over $[0,1]^{n}$ is attained at an indicator vector of a minimizer of $f$.
- Edmonds' greedy algorithm computes a subgradient of the Lovász extension at any point with $n$ evaluations of $f$.
- The cutting plane theorem above, with its expected oracle-call bound, applied to the separation oracle given by subgradients.
- Element-fixing lemma for the strongly polynomial algorithm: a sufficiently accurate approximate minimizer certifies that some element lies in every minimizer, in none, or is implied by another element.

## Depends on

- [Value and independence oracle models](../submodular-maximization-and-oracle-complexity/value-and-independence-oracle-models.md)

## Proof depends on

- [Value and independence oracle models](../submodular-maximization-and-oracle-complexity/value-and-independence-oracle-models.md)
- [Lovász's convexity characterization of submodularity](../../../Combinatorics/matroid-theory/submodular-optimization/lovasz-extension-convexity-theorem.md)
- [Polynomial-time submodular minimization via the ellipsoid method](../../../Combinatorics/matroid-theory/submodular-optimization/gls-ellipsoid-submodular-minimization.md)
- [Edmonds' submodular function minimization duality theorem](../../../Combinatorics/matroid-theory/submodular-optimization/edmonds-submodular-minimization-duality.md)

## Sources

- Y. T. Lee, A. Sidford and S. C. Wong, "A faster cutting plane method and its implications for combinatorial and convex optimization", 2015 IEEE 56th Annual Symposium on Foundations of Computer Science (FOCS 2015), 1049–1065, [https://doi.org/10.1109/focs.2015.68](https://doi.org/10.1109/focs.2015.68) (main results, as stated in the abstract: the cutting plane method with an expected $O(n\log(nR/\varepsilon))$ oracle evaluations and the weakly and strongly polynomial submodular minimization bounds).
