# The DISCRETE HAM SANDWICH search problem

This page defines DISCRETE HAM SANDWICH, an explicit search problem asking for a single hyperplane that cuts each of several finite point sets in $n$-dimensional space into two parts of the same size.

Here $n$ is a positive integer and $\mathbb R^n$ is $n$-dimensional real space. An integer point is a point all of whose coordinates are integers. A hyperplane is a set $H=\{y\in\mathbb R^n : a\cdot y=b\}$ with $a\in\mathbb R^n\setminus\{0\}$ and $b\in\mathbb R$. Its two sides are the half-spaces $\{y : a\cdot y<b\}$ and $\{y : a\cdot y>b\}$. Each point counts with mass $1$.

**Definition.** Given $n$ finite sets of integer points in $\mathbb R^n$, find a hyperplane splitting each set into two equal halves. A point lying on the hyperplane may be placed on either side, or may even be split arbitrarily, with non-negative parts of its mass summing to $1$ going to the two sides. The halves are equal when each side receives exactly half of the total mass of each set.

## Depends on

- [The class TFNP](../../total-search-problems/tfnp.md)

## Proof depends on

None.

## Sources

- Aris Filos-Ratsikas and Paul W. Goldberg, "The Complexity of Splitting Necklaces and Bisecting Ham Sandwiches", STOC (2019), arXiv:1805.12559. Definition of Discrete Ham Sandwich (def:dhs).
