# Lovász's convexity characterization of submodularity

A set function $f$ with $f(\emptyset) = 0$ is submodular if and only if its Lovász extension $\hat{f}$ is convex on $[0, 1]^E$; when submodular, $\hat{f}$ is the support function of the base polyhedron $B(f)$ and its minimum over $[0, 1]^E$ equals $\min_{S \subseteq E} f(S)$.

Let $E$ be a finite set and let $f : 2^E \to \mathbb{R}$ satisfy $f(\emptyset) = 0$, with Lovász extension $\hat{f} : [0, 1]^E \to \mathbb{R}$.

1. (**Convexity equivalence**) $f$ is submodular if and only if $\hat{f}$ is convex on $[0, 1]^E$ (equivalently, $\hat{f}$ is convex on $\mathbb{R}_{\ge 0}^E$).
2. (**Support function of the base polyhedron**) If $f$ is submodular, then for every $x \in [0, 1]^E$,

$$
\hat{f}(x) = \max_{w \in B(f)} w^\top x,
$$

and any greedy extreme base $w^* \in B(f)$ ordered by $x_{\pi(1)} \ge \cdots \ge x_{\pi(n)}$ is a subgradient of $\hat{f}$ at $x$.

3. (**Exact continuous relaxation of SFM**) For every set function $f$ with $f(\emptyset) = 0$ (and in particular every submodular $f$),

$$
\min_{x \in [0, 1]^E} \hat{f}(x) = \min_{S \subseteq E} f(S),
$$

and for any $x \in [0, 1]^E$, at least one set $S_i$ ($i \in \{0, 1, \dots, n\}$, where $S_0 = \emptyset$ and $S_i = \{\pi(1), \dots, \pi(i)\}$ for $i \ge 1$) satisfies $f(S_i) \le \hat{f}(x)$.

## Proof idea

If $f$ is submodular, Edmonds' polymatroid greedy theorem shows that the greedy base $w^* \in B(f)$ ordered by $x$ satisfies $\max_{w \in B(f)} w^\top x = (w^*)^\top x$, which telescopes directly to $\hat{f}(x)$. As the pointwise maximum of linear functions $x \mapsto w^\top x$ over the compact set $B(f)$, $\hat{f}$ is convex and $w^* \in \partial \hat{f}(x)$. Conversely, if $\hat{f}$ is convex, then for any $A, B \subseteq E$, convexity and positive homogeneity give

$$
\frac{1}{2} \bigl(f(A \cup B) + f(A \cap B)\bigr) = \hat{f}\Bigl(\frac{\chi^{A \cup B} + \chi^{A \cap B}}{2}\Bigr) = \hat{f}\Bigl(\frac{\chi^A + \chi^B}{2}\Bigr) \le \frac{1}{2}\bigl(\hat{f}(\chi^A) + \hat{f}(\chi^B)\bigr) = \frac{1}{2}\bigl(f(A) + f(B)\bigr),
$$

proving submodularity (where $\chi^{A \cup B} + \chi^{A \cap B} = \chi^A + \chi^B$ and $A \cap B \subseteq A \cup B$ lie in a common chain). Part (3) follows immediately from $\hat{f}(x) = \mathbb{E}[f(\{e : x_e \ge \lambda\})] \ge \min_S f(S)$ and $\hat{f}(\chi^S) = f(S)$.

## Depends on

- [Lovász extension of a set function](lovasz-extension-of-set-function.md)
- [Polymatroids and submodular base polyhedra](../matroid-polytopes-and-polymatroids/polymatroid-and-base-polyhedron.md)

## Proof depends on

- [Edmonds' polymatroid greedy theorem](../matroid-polytopes-and-polymatroids/edmonds-polymatroid-greedy-theorem.md)
- [Diminishing marginal returns characterize submodularity](../../../ComputerScience/algorithm-design-and-optimization/greedy-algorithms-and-matroids/submodular-maximization-and-oracle-complexity/diminishing-marginal-returns.md)

## Sources

- L. Lovász, "Submodular functions and convexity", in *Mathematical Programming: The State of the Art* (A. Bachem, M. Grötschel, and B. Korte, eds.), Springer, 1983, 235–257, Proposition 4.1, <https://doi.org/10.1007/978-3-642-68874-4_10>
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §6.3, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, Ch. 44 (§44.1), <https://link.springer.com/book/9783540443896>
