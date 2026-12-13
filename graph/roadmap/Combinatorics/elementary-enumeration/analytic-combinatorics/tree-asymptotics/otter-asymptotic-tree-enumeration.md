# Otter's asymptotic enumeration theorem for unlabeled trees

The numbers of unlabeled rooted and unrooted trees with $n$ vertices grow like $b\,\alpha^nn^{-3/2}$ and $2\pi b^3\alpha^nn^{-5/2}$, with $\alpha=2.9557\ldots$ the reciprocal of the radius of convergence of the rooted-tree series.

Let $r_n$ and $t_n$ be the numbers of isomorphism classes of rooted and of unrooted unlabeled trees with $n$ vertices, and $r(x)=\sum_{n\ge1}r_nx^n$, $t(x)=\sum_{n\ge1}t_nx^n$.

**Theorem.**

1. (Otter's equations) As formal power series, $r(x)=x\exp\big(\sum_{k\ge1}r(x^k)/k\big)$ and $t(x)=r(x)-\tfrac12\big(r(x)^2-r(x^2)\big)$.
2. The series $r$ has radius of convergence $\rho=1/\alpha\in(0,1)$, with $r(\rho)=1$ and a square-root singularity at $\rho$, and there is $b>0$ such that, as $n\to\infty$,

$$r_n\sim b\,\alpha^nn^{-3/2},\qquad t_n\sim2\pi b^3\,\alpha^nn^{-5/2},$$

where $\alpha=2.95576528565\ldots$ and $b=0.43992401257\ldots$.

The unrooted count is smaller than the rooted count by a factor of order $n$, reflecting that a typical large tree has trivial automorphism group.

## Context

Graduate analytic combinatorics. Otter introduced the dissimilarity characteristic of a tree, which turns rooted counts into unrooted ones, and determined the constant $\alpha$; Pólya had already obtained the exponential growth of rooted trees and of chemical trees. The numerical constants are computed from the functional equation, not given in closed form. The same mechanism gives the growth of alkane counts in [Otter's asymptotic enumeration theorem for alkanes](../../../../Chemistry/chemical-informatics-and-molecular-design/chemical-enumeration-and-molecular-topology/otter-asymptotic-alkane-enumeration.md).

## Depends on

None.

## Proof depends on

- [Ordinary generating function of a multiset class](../symbolic-methods-and-marked-parameters/ordinary-symbolic-method/multiset-generating-function.md)
- [Branches of an implicit equation at a quadratic point](../singularity-analysis/recursive-schemas/quadratic-implicit-branches.md)
- [Transfer of an expansion at one singularity](../singularity-analysis/transfer-theorems/single-singularity-transfer.md)

## Expansion

(1) A rooted tree is a root with a multiset of rooted subtrees, counted by the [multiset generating function](../symbolic-methods-and-marked-parameters/ordinary-symbolic-method/multiset-generating-function.md); the unrooted equation is Otter's dissimilarity theorem, rooting at a vertex or at an edge, with an unordered pair of rooted trees for edge-rooting. (2) Write $r=x\,e^{r}\,E(x)$ with $E(x)=\exp(\sum_{k\ge2}r(x^k)/k)$ analytic on a disk of radius $\rho^{1/2}>\rho$; the implicit function $F(x,y)=y-xE(x)e^y$ fails to be invertible where $F_y=0$, that is $y=1$, which gives $r(\rho)=1$ and, by [the branches of an implicit equation at a quadratic point](../singularity-analysis/recursive-schemas/quadratic-implicit-branches.md), a square-root singularity, and [the transfer theorem](../singularity-analysis/transfer-theorems/single-singularity-transfer.md) gives $r_n\sim b\alpha^nn^{-3/2}$. In $t$ the singular terms of order $(1-x/\rho)^{1/2}$ cancel between $r$ and $\tfrac12r^2$, leaving a $(1-x/\rho)^{3/2}$ term, which gives the $n^{-5/2}$ law with constant $2\pi b^3$. What a good expansion still adds, as pages of their own, is Otter's dissimilarity theorem (equivalently the dissymmetry theorem, vertex-rooted plus edge-rooted minus arc-rooted trees count each tree once) and the cancellation of the $(1-x/\rho)^{1/2}$ terms in $t$, with the resulting $(1-x/\rho)^{3/2}$ expansion.

## Sources

- Richard Otter, *The Number of Trees*, Annals of Mathematics 49 (1948), no. 3, 583–599. <https://doi.org/10.2307/1969046>
- G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*, Springer, 1987, chapter *Asymptotic Evaluation of the Number of Combinations*, pp. 75–95. <https://doi.org/10.1007/978-1-4612-4664-0>
