# The maximally balanced tree minimizes convex balance value metaconcepts

Let $f:\mathbb{R}_{\ge0}\to\mathbb{R}$ be strictly increasing and convex and let $\Phi^{\mathcal{B}}_f$ be the [balance value metaconcept](balance-value-metaconcept.md). For every $n\ge1$, the maximally balanced tree $T^{mb}_n$, the binary tree in which every inner vertex has balance value at most $1$, minimizes $\Phi^{\mathcal{B}}_f$ on $\mathcal{BT}^\ast_n$. It is the unique minimizer if, in addition, $f(1)-f(0)<f(2)-f(1)$.

## Depends on

- [Balance value metaconcept](balance-value-metaconcept.md)

## Proof depends on

- [Minimum Colless index](../tree-balance-indices/minimum-colless-index.md), for $c_n$ and its attainment by $T^{mb}_n$.
- [The fully balanced tree minimizes the balance value metaconcept](bvm-fully-balanced-minimizes.md), for $n$ a power of two.

## Expansion

For $n$ a power of two, $T^{mb}_n=T^{fb}_h$. Otherwise the minimum Colless index $c_n$ is at least $2$ for $n\ge5$ (Lemma 3.9). The balance value sequence of $T^{mb}_n$ has $c_n$ entries $1$ and $n-1-c_n$ entries $0$, and any other tree has Colless index at least $c_n$. Replacing $f$ by $f-f(0)$, convexity gives $f(b)\ge b\,f(1)$ for integers $b\ge2$, strictly under the increment condition, which is what Lemmas 3.10 and 3.11 need. Without the strict increment condition uniqueness can fail: as a derived example, for $f(b)=b$ two trees with six leaves minimize. The special case $f(b)=b^2$, with its unique minimizer, is on [Extremal values and moments of the quadratic Colless index](../../combinatorial-phylogenetics/quadratic-colless-index/extremal-values-and-moments-of-the-quadratic-colless-index.md).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Theorem 3.8 with Lemmas 3.9–3.11 and its proof (pp. 26–29).
