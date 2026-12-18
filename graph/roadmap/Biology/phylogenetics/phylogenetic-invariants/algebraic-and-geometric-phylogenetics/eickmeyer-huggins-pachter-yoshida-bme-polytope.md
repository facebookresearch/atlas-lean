# Eickmeyer-Huggins-Pachter-Yoshida optimality of neighbor-joining and the BME polytope

The balanced minimum-evolution problem is a linear program over the BME polytope, the convex hull of the Pauplin vectors of all binary trees; neighbor-joining is a greedy procedure on this polytope, and its faces corresponding to cherries and clades determine when it returns the BME tree.

Let $n\ge4$ and for an unrooted binary tree $T$ with leaves $[n]$ let $x(T)\in\mathbb R^{\binom n2}$ have entries $x_{ij}(T)=2^{\,n-1-\tau_{ij}(T)}$, where $\tau_{ij}(T)$ is the number of edges on the path from $i$ to $j$. The BME polytope is $\mathcal P_n=\mathrm{conv}\{x(T)\}$; for a dissimilarity $d$ the BME tree minimizes $\langle x(T),d\rangle$.

**Theorem (Eickmeyer–Huggins–Pachter–Yoshida, 2008).** Under the hypotheses above, every $x(T)$ is a vertex of $\mathcal P_n$, so the BME problem is linear optimization over $\mathcal P_n$; the trees containing a fixed cherry span a face of $\mathcal P_n$, and neighbor-joining selects the cherry by optimizing a linear functional over these faces. Consequently, for $n\ge5$ there are dissimilarities $d$ on which NJ returns a tree other than the BME tree, while NJ returns the BME tree on an explicit open cone of dissimilarities strictly containing the tree metrics:

$$
\mathrm{BME}(d)=\operatorname*{arg\,min}_{T}\ \langle x(T),d\rangle,\qquad \min_{T}\langle x(T),d\rangle=\min_{x\in\mathcal P_n}\langle x,d\rangle,\qquad \langle x(T),d\rangle=2^{\,n-2}\,L_d(T)\ \text{for tree metrics }d\text{ on }T .
$$

Here $L_d(T)$ is the tree length, by Pauplin's formula $L_d(T)=\sum_{i<j}2^{1-\tau_{ij}}d_{ij}$ for tree metrics on $T$.

## Depends on

- [The balanced minimum-evolution length of a tree metric is the tree length](../../distance-methods/pauplin-s-formula-and-balanced-minimum-evolution/bme-length-eq-length.md)

## Proof depends on

- [The balanced minimum-evolution length of a tree metric is the tree length](../../distance-methods/pauplin-s-formula-and-balanced-minimum-evolution/bme-length-eq-length.md)
- [Minimizing the Q-criterion is minimizing the local star BME length of the join](../../distance-methods/neighbor-joining-and-balanced-minimum-evolution/q-criterion-le-iff-cherry-length-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pauplin coordinates of trees and the BME polytope.
2. Faces of the polytope corresponding to clades/cherries.
3. NJ as greedy optimization and the regions of distance space where NJ returns the BME tree.

## Sources

- [K. Eickmeyer, P. Huggins, L. Pachter and R. Yoshida, *On the optimality of the neighbor-joining algorithm*, Algorithms for Molecular Biology (2008)](https://doi.org/10.1186/1748-7188-3-5)
