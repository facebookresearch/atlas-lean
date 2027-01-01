# Otter's asymptotic enumeration theorem for alkanes

The numbers of alkyl radicals and of constitutional alkane isomers with $n$ carbons grow like $b_4\,\beta^nn^{-3/2}$ and $c_4\,\beta^nn^{-5/2}$ with $\beta=2.81546\ldots$, by the square-root-singularity mechanism of Pólya's alkyl equation.

Let $a_n$ and $c_n$ be the numbers of alkyl radicals and of alkane trees with $n$ carbons, with generating function $A(x)=\sum_{n\ge0}a_nx^n$, as in the [Cayley–Pólya functional equation](cayley-polya-alkane-functional-equation.md).

**Theorem.** $A$ has radius of convergence $1/\beta\in(0,1)$ with a square-root singularity at $1/\beta$, and there are constants $b_4,c_4>0$ with

$$a_n\sim b_4\,\beta^nn^{-3/2},\qquad c_n\sim c_4\,\beta^nn^{-5/2},\qquad \beta=2.81546\ldots .$$

As for unlabeled trees in general, the unrooted count is smaller than the rooted count by a factor of order $n$.

## Context

Graduate analytic combinatorics applied to chemistry. Pólya obtained the exponential growth of the numbers of alkyl radicals and alkanes from his functional equations, and Otter's dissimilarity method gives the $n^{-5/2}$ law for unrooted counts; the same mechanism for all unlabeled trees is [Otter's asymptotic enumeration theorem for unlabeled trees](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/tree-asymptotics/otter-asymptotic-tree-enumeration.md). The numerical constant $\beta$ is computed from the functional equation, not given in closed form.

## Depends on

- [Cayley–Pólya functional equation and dissymmetry theorem for alkyl radicals and alkanes](cayley-polya-alkane-functional-equation.md)

## Proof depends on

- [Cayley–Pólya functional equation and dissymmetry theorem for alkyl radicals and alkanes](cayley-polya-alkane-functional-equation.md)
- [Branches of an implicit equation at a quadratic point](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/recursive-schemas/quadratic-implicit-branches.md)
- [Transfer of an expansion at one singularity](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md)

## Expansion

Write $A=1+x\,Z(S_3;A)$ as $F(x,A)=0$ with $F(x,y)=y-1-\tfrac x6\big(y^3+3yA(x^2)+2A(x^3)\big)$, in which $A(x^2)$ and $A(x^3)$ are analytic on a disk of radius $\beta^{-1/2}>\beta^{-1}$; the implicit function fails to be invertible where $F_y=0$, which by [the branches of an implicit equation at a quadratic point](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/recursive-schemas/quadratic-implicit-branches.md) gives a square-root singularity at $1/\beta$, and [the transfer theorem](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md) gives $a_n\sim b_4\beta^nn^{-3/2}$. In the dissymmetry formula for $C$, the singular terms of order $(1-\beta x)^{1/2}$ cancel, leaving a $(1-\beta x)^{3/2}$ term, which gives the $n^{-5/2}$ law. What a good expansion still adds, as a page of its own, is the cancellation of the $(1-\beta x)^{1/2}$ terms in the dissymmetry formula for $C$, with the resulting $(1-\beta x)^{3/2}$ expansion; the dissymmetry formula itself comes from the [Cayley–Pólya page](cayley-polya-alkane-functional-equation.md).

## Sources

- Richard Otter, *The Number of Trees*, Annals of Mathematics 49 (1948), no. 3, 583–599. <https://doi.org/10.2307/1969046>
- G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*, Springer, 1987, chapters *Chemical Compounds*, pp. 58–74, and *Asymptotic Evaluation of the Number of Combinations*, pp. 75–95. <https://doi.org/10.1007/978-1-4612-4664-0>
