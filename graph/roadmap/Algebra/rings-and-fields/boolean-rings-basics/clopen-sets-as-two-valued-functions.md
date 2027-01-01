# Clopen subsets as continuous two-valued functions

Let $X$ be a topological space, and give the field $\mathbb F_2$ with two elements the discrete topology. The set $C(X,\mathbb F_2)$ of continuous maps $X\to\mathbb F_2$ is a [Boolean ring](boolean-ring.md) under pointwise addition and multiplication. The subsets of $X$ that are both open and closed form a [Boolean ring](ring-from-a-boolean-algebra.md) under symmetric difference and intersection. The map that sends a clopen subset $U$ to its characteristic function

$$
1_U\colon X\longrightarrow\mathbb F_2,\qquad 1_U(x)=1\iff x\in U,
$$

is a ring isomorphism from the second ring onto the first. Its inverse sends $f$ to $f^{-1}(1)$.

## Depends on

- [Boolean ring](boolean-ring.md)
- [The ring of a Boolean algebra](ring-from-a-boolean-algebra.md), for intersection and symmetric difference
- [Clopen subsets of a topological space](../../../Topology/topological-spaces/clopen-sets/clopen-subsets-of-a-topological-space.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [A map into a product space is continuous iff each coordinate function is continuous](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md), for the continuity of sums and products of two maps into $\mathbb F_2$

## Expansion

First compare the statement with (1.2) of the cited book, which treats characteristic functions.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (1.2), pp. 1–2, for characteristic functions and the operations on the clopen sets.
