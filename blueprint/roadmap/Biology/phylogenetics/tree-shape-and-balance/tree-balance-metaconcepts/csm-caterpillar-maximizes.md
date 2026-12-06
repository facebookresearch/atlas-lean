# The caterpillar maximizes the clade size metaconcept on arbitrary trees

Let $f:\mathbb{R}_{\ge2}\to\mathbb{R}$ be increasing and let $\Phi^{\mathcal{N}}_f$ be the [clade size metaconcept](clade-size-metaconcept.md). For every $n\ge1$:

1. the caterpillar $T^{cat}_n$ maximizes $\Phi^{\mathcal{N}}_f$ on $\mathcal{BT}^\ast_n$;
2. if $f$ is also 2-positive, $T^{cat}_n$ maximizes $\Phi^{\mathcal{N}}_f$ on $\mathcal{T}^\ast_n$, and it is the unique maximizer there when $f$ is strictly increasing.

## Depends on

- [Clade size metaconcept](clade-size-metaconcept.md)

## Proof depends on

- [GFB trees minimize concave subtree-size indices](../greedy-from-the-bottom-trees/gfb-trees-minimize-concave-subtree-size-indices.md), for maximization on binary trees: directly for strictly increasing $f$, and through $f(x)+\varepsilon x$ for increasing $f$.

## Expansion

*Binary trees (part 1).* For $n=1$ there is a single tree. For $n\ge2$ and $\varepsilon>0$, the function $f_\varepsilon(x)=f(x)+\varepsilon x$ is strictly increasing on $\mathbb{R}_{\ge2}$, so by the linked GFB result $\Phi^{\mathcal{N}}_{f_\varepsilon}(T)<\Phi^{\mathcal{N}}_{f_\varepsilon}(T^{cat}_n)$ for every binary $T\ne T^{cat}_n$. Since $\Phi^{\mathcal{N}}_{f_\varepsilon}(T)=\Phi^{\mathcal{N}}_f(T)+\varepsilon\sum_{v\ \text{inner}}n_v$ is a finite sum, letting $\varepsilon\downarrow0$ gives $\Phi^{\mathcal{N}}_f(T)\le\Phi^{\mathcal{N}}_f(T^{cat}_n)$. Strictness is not preserved in the limit, and none is claimed for merely increasing $f$. This direct argument differs from the printed one, which compares sorted clade size sequences entrywise (Lemma 3.4) using Proposition 2.11.

*Arbitrary trees (part 2).* Take a vertex with at least three children and insert a new vertex $w$ above all but one of those children. Every old inner vertex has the same descendant leaves as before. The only new term in the score is $f(n_w)>0$, since $w$ has at least two descendant leaves and $f$ is 2-positive. Repeating the step produces a binary refinement with strictly larger score than the original non-binary tree. By part 1 its score is at most the caterpillar's. 2-positivity is needed: as a derived example, for $f(x)=x-3$ the star with $3$ leaves scores $0$ and the caterpillar $-1$. On binary trees, uniqueness for strictly increasing $f$ is the result on the linked GFB page and is not restated as a new claim here. Together with the minimizing results this gives the source's imbalance-index conclusions on $\mathcal{T}^\ast_n$: for 2-positive, strictly increasing $f$ that is strictly concave (Corollary 3.16, with the GFB minimizer, which is fully balanced when $n=2^h$) or strictly convex (Corollary 3.20, with the [maximally balanced minimizer](csm-maximally-balanced-minimizes-strictly-convex.md)).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Proposition 3.15 and its proof (pp. 32–33), extending Proposition 2.11 (p. 12, adapted from Cleary, Fischer and St. John 2025, Theorem 4.3) with Lemma 3.4 (p. 21); Corollaries 3.16 (p. 33) and 3.20 (p. 35).
