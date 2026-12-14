# Koutis–Williams O*(2^k) algebraic k-path

Williams, building on Koutis's algebraic approach, gave a randomized algorithm that decides whether a graph contains a simple path on $k$ vertices in $O^{\ast}(2^{k})$ time, by detecting multilinear monomials of a path-generating polynomial over a field of characteristic two.

**Theorem (Williams, 2009).** There are a polynomial $p$ and a randomized algorithm that, given a finite undirected graph $G$ with $n$ vertices and an integer $k$ with $1 \le k \le n$, runs in time $O(2^{k} \cdot p(n))$ and decides whether $G$ contains a simple path on $k$ distinct vertices, with one-sided error: if $G$ has no such path the answer is always "no", and if $G$ has one the answer is "yes" with probability at least $\frac{1}{2}$. Equivalently, in the usual notation $O^{\ast}$ that suppresses polynomial factors, the $k$-path problem is solvable in randomized time $O^{\ast}(2^{k})$; the same bound holds for paths with $k$ edges.

## Expansion

For $k = 1$ the answer is "yes" exactly when $n \ge 1$. For $k \ge 2$ introduce a variable $x_v$ for each vertex and define the labelled walk polynomial $P_k = \sum_{W} \prod_{i=1}^{k} y_{i, w_i}\, x_{w_i}$ over all walks $W = (w_1, \dots, w_k)$ on $k$ vertices, where the $y_{i,v}$ are step labels. It is computed by an arithmetic circuit of size $O(k(n + m))$ by the dynamic program $Q_1(v) = y_{1,v} x_v$ and $Q_{i+1}(v) = y_{i+1, v}\, x_v \sum_{u \sim v} Q_i(u)$, with $P_k = \sum_v Q_k(v)$. A simple path contributes a multilinear monomial in the $x$'s, and walks that repeat a vertex contribute monomials with a squared variable; the step labels make the coefficients of distinct paths distinct polynomials, so they cannot cancel identically.

The circuit is evaluated over the group algebra $\mathcal{A} = \mathbb{F}_{2^{\ell}}[\mathbb{Z}_2^{k}]$, whose elements are vectors of length $2^{k}$ over $\mathbb{F}_{2^{\ell}}$, with each $x_v$ replaced by $1 + g_v$ for a uniformly random $g_v \in \mathbb{Z}_2^{k}$ and each $y_{i,v}$ by a uniformly random field element. No general convolution (and in particular no Walsh–Hadamard inversion, which is singular in characteristic two) is needed: every multiplication in the circuit is by a field scalar or by an element $1 + g_v$, and multiplying a vector by $1 + g_v$ adds to it the vector permuted by translation by $g_v$, which costs $O(2^{k})$ field operations; additions also cost $O(2^{k})$. Since $g^{2} = 1$ and the characteristic is two, $(1 + g_v)^{2} = 0$, so every non-multilinear monomial vanishes; the product $\prod_i (1 + g_{v_i})$ for a path is nonzero when the $g_{v_i}$ are linearly independent over $\mathbb{F}_2$, which happens with probability bounded below by an absolute constant, and then by the Schwartz–Zippel lemma with $2^{\ell} \ge 4k$ the random step labels prevent the surviving terms from cancelling with probability at least $1/2$ overall after a constant number of repetitions. The total cost is $O(2^{k} \cdot k (n + m))$ field operations on $O(\log k)$-bit field elements.

Key unstated prerequisites needed before this node is ready for formalization:

- The labelled walk polynomial and its circuit of size $O(k(n + m))$.
- The group algebra $\mathbb{F}_{2^{\ell}}[\mathbb{Z}_2^{k}]$: $(1+g)^{2} = 0$, and $\prod_{i=1}^{k}(1 + g_i) \ne 0$ when $g_1, \dots, g_k$ are linearly independent over $\mathbb{F}_2$.
- The cost $O(2^{k})$ of multiplying an element of the group algebra by $1 + g$ or by a scalar.
- Schwartz–Zippel lemma.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Williams, "Finding paths of length $k$ in $O^{\ast}(2^{k})$ time", Information Processing Letters 109(6) (2009), 315–318, [https://doi.org/10.1016/j.ipl.2008.11.004](https://doi.org/10.1016/j.ipl.2008.11.004) (main theorem, the randomized $O(2^{k}\cdot\mathrm{poly}(n,k))$-time algorithm, stated in Section 1, with the evaluation over the group algebra in the following sections).
