# Otter's asymptotic enumeration theorem for trees and alkanes

The numbers of unlabeled rooted and unrooted trees with $n$ vertices grow like $b\,\alpha^nn^{-3/2}$ and $2\pi b^3\alpha^nn^{-5/2}$ with $\alpha\approx2.9558$; the same square-root-singularity mechanism gives growth $\beta^nn^{-5/2}$, $\beta\approx2.8155$, for alkane isomers.

Let $r_n$ and $t_n$ be the numbers of isomorphism classes of rooted and of unrooted unlabeled trees with $n$ vertices, and $r(x)=\sum_{n\ge1}r_nx^n$, $t(x)=\sum_{n\ge1}t_nx^n$. Let $a_n$ and $t^{(4)}_n$ be the numbers of alkyl radicals and alkane trees with $n$ carbons, as defined in the [Cayley–Pólya functional equation](cayley-polya-alkane-functional-equation.md), with generating function $A(x)$.

**Theorem.**

1. (Otter's equations) $r(x)=x\exp\big(\sum_{k\ge1}r(x^k)/k\big)$ and $t(x)=r(x)-\tfrac12\big(r(x)^2-r(x^2)\big)$.
2. The series $r$ has radius of convergence $\rho=1/\alpha\in(0,1)$, with $r(\rho)=1$ and a square-root singularity at $\rho$, and there is $b>0$ such that, as $n\to\infty$,

$$r_n\sim b\,\alpha^nn^{-3/2},\qquad t_n\sim2\pi b^3\,\alpha^nn^{-5/2},$$

where $\alpha=2.95576528565\ldots$ and $b=0.43992401257\ldots$.
3. (Alkanes) $A$ has radius of convergence $1/\beta\in(0,1)$ with a square-root singularity there, and there are constants $b_4,c_4>0$ with

$$a_n\sim b_4\,\beta^nn^{-3/2},\qquad t^{(4)}_n\sim c_4\,\beta^nn^{-5/2},\qquad \beta=2.81546\ldots .$$

In each case the unrooted count is smaller than the rooted count by a factor of order $n$, reflecting that a typical large tree has trivial automorphism group.

## Context

Graduate analytic combinatorics. Otter introduced the dissimilarity characteristic and the constant $\alpha$; Pólya had already obtained the growth of alkane counts. The numerical constants are computed from the functional equations, not given in closed form.

## Depends on

- [Cayley–Pólya functional equation and dissymmetry theorem for alkyl radicals and alkanes](cayley-polya-alkane-functional-equation.md)

## Proof depends on

- [Cayley–Pólya functional equation and dissymmetry theorem for alkyl radicals and alkanes](cayley-polya-alkane-functional-equation.md)

## Expansion

(1) A rooted tree is a root with a multiset of rooted subtrees, counted by the multiset (Pólya exponential) construction; the unrooted equation is the dissymmetry theorem with an unordered pair of rooted trees for edge-rooting. (2) Write $r=x\,e^{r}\,E(x)$ with $E(x)=\exp(\sum_{k\ge2}r(x^k)/k)$ analytic on a disk of radius $\rho^{1/2}>\rho$; the implicit function $F(x,y)=y-xE(x)e^y$ fails to be invertible where $F_y=0$, that is $y=1$, which gives $r(\rho)=1$ and a square-root singularity, and transfer theorems give $r_n\sim b\alpha^nn^{-3/2}$. In $t$ the singular terms of order $(1-x/\rho)^{1/2}$ cancel between $r$ and $\tfrac12r^2$, leaving a $(1-x/\rho)^{3/2}$ term, which gives the $n^{-5/2}$ law with constant $2\pi b^3$. (3) is the same argument applied to $A=1+xZ(S_3;A)$ and to the alkane formula, where the terms $A(x^k)$, $k\ge2$, are analytic beyond $1/\beta$. Missing prerequisites on the graph: the implicit-function square-root singularity lemma and the Flajolet–Odlyzko transfer theorem.

## Sources

- Richard Otter, *The Number of Trees*, The Annals of Mathematics 49 (1948), no. 3, 583. <https://doi.org/10.2307/1969046>
- G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*, Springer, 1987. <https://doi.org/10.1007/978-1-4612-4664-0>
