# The explicit-construction class APEPP

This page defines the class of total search problems whose totality comes from the fact that a map from shorter strings to longer strings misses some string. Explicit constructions justified by the probabilistic method fall into this class.

A search problem $\Pi$ is a relation between inputs $x$ and solutions $y$, and $\Pi_x=\{y:(x,y)\in\Pi\}$ is the set of solutions of $x$. For a Boolean circuit $C:\{0,1\}^n\to\{0,1\}^m$, $\mathrm{Im}(C)=\{C(w):w\in\{0,1\}^n\}$ is its image. Avoid with stretch $m$ is the following search problem: given such a circuit $C$ with $m>n$, output a string $y\in\{0,1\}^m$ with $y\notin\mathrm{Im}(C)$.

**Definition.** **$\mathrm{APEPP}$** (Abundant Empty Pigeonhole Principle) is the class of total search problems polynomial-time reducible to Avoid with stretch $m=n+1$: a problem belongs to $\mathrm{APEPP}$ if there are polynomial-time maps $x\mapsto C_x$ and $(x,y)\mapsto g(x,y)$ such that $g(x,y)\in\Pi_x$ whenever $y\notin\mathrm{Im}(C_x)$. Its totality is the dual weak pigeonhole principle: a map $\{0,1\}^n\to\{0,1\}^{n+1}$ is not surjective.

Here $C_x:\{0,1\}^n\to\{0,1\}^{n+1}$ is the circuit that the reduction computes from the input $x$. The map $g$ turns any string $y$ outside the image of $C_x$ into a solution of $x$.

## Remarks

The larger class $\mathrm{PEPP}$ of Kleinberg, Korten, Mitropolsky and Papadimitriou is based on the empty pigeonhole principle with a single extra hole.

## Depends on

- [The range avoidance problem Avoid and its restriction C-Avoid to a circuit class](range-avoidance-problem.md)
- [Search relations](../../total-search-problems/search-rel.md)
- [Search reductions](../../total-search-problems/search-red.md)

## Proof depends on

None.

## Sources

- Robert Kleinberg, Oliver Korten, Daniel Mitropolsky and Christos Papadimitriou, "Total Functions in the Polynomial Hierarchy", ITCS (2021), LIPIcs 185.
- Oliver Korten, "The Hardest Explicit Construction", FOCS (2021), arXiv:2106.00875. Section 2 (Definitions), definition of $\mathrm{APEPP}$ as the class of search problems polynomial-time reducible to Empty.
