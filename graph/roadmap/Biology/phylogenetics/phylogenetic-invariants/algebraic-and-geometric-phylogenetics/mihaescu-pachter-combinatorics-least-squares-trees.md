# Mihaescu-Pachter combinatorics of least-squares trees

Ordinary least-squares edge lengths on a fixed tree topology have closed forms: the length of an internal edge is a combination of average distances between the four subtrees around it, weighted by subtree sizes.

Let $T$ be an unrooted binary tree with leaf set $X$, $\lvert X\rvert\ge4$, and $d$ a dissimilarity on $X$. Let $e$ be an internal edge separating subtrees $A,B$ on one side from $C,D$ on the other, with $n_A,n_B,n_C,n_D\ge1$ leaves, and let $\bar d_{UV}$ be the average of $d(u,v)$ over $u\in U$, $v\in V$. Let $\ell^{\mathrm{OLS}}$ minimize $\sum_{x<y}\big(d(x,y)-\sum_{f\in\mathrm{path}(x,y)}\ell_f\big)^2$.

**Theorem (Mihaescu–Pachter, 2008).** Under the hypotheses above, the OLS length of $e$ is

$$
\ell^{\mathrm{OLS}}_e=\tfrac12\Big[\lambda\,(\bar d_{AC}+\bar d_{BD})+(1-\lambda)(\bar d_{AD}+\bar d_{BC})-\bar d_{AB}-\bar d_{CD}\Big],\qquad \lambda=\frac{n_An_D+n_Bn_C}{(n_A+n_B)(n_C+n_D)} .
$$

In particular $\ell^{\mathrm{OLS}}_e$ depends on $d$ only through averages over the four subtrees adjacent to $e$, and it equals the true length when $d$ is a tree metric on $T$.

## Depends on

- [Split decomposition of a tree metric and uniqueness of lengths](../../distance-methods/neighbor-joining/split-decomposition-of-a-tree-metric-and-uniquen.md)

## Proof depends on

- [Split decomposition of a tree metric and uniqueness of lengths](../../distance-methods/neighbor-joining/split-decomposition-of-a-tree-metric-and-uniquen.md)
- [The balanced minimum-evolution length of a tree metric is the tree length](../../distance-methods/pauplin-s-formula-and-balanced-minimum-evolution/bme-length-eq-length.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. OLS fitting of edge lengths on a fixed topology as a linear projection.
2. Closed-form coefficients via subtree sizes (Vach-type formulas).
3. Combinatorial consequences for minimum-evolution criteria.

## Sources

- [R. Mihaescu and L. Pachter, *Combinatorics of least-squares trees*, Proceedings of the National Academy of Sciences (2008)](https://doi.org/10.1073/pnas.0802089105)
