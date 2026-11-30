# Algebraicity and degree of a constructible real number

Let $x\in\mathbb R$ be a [constructible real number](is-constructible.md). Then $x$ is algebraic over $\mathbb Q$, and there exists an integer $k\geq 0$ such that

$$
[\mathbb Q(x):\mathbb Q]=2^k.
$$

Here $\mathbb Q(x)$ is the smallest subfield of $\mathbb R$ containing $\mathbb Q$ and $x$. The case $k=0$ includes rational numbers. The conclusion is a necessary condition for constructibility, not a sufficient one for an arbitrary algebraic real number.

## Proof sketch

Induction on the finite expression using rational constants, field operations and square roots places $x$ in a finite tower of extensions, each of degree one or two. For a binary operation, build the second operand's tower over the first operand's field so both lie in a common tower. The tower law gives a finite extension $L/\mathbb Q$ containing $x$ with $[L:\mathbb Q]=2^n$. Thus $x$ is algebraic and $[\mathbb Q(x):\mathbb Q]$ divides $2^n$, so it is itself a power of two.

## Depends on

- [Constructible real numbers](is-constructible.md).

## Proof depends on

None beyond the statement prerequisite.

## Sources

- Joseph Lipman, [*Notes and Exercises on Constructibility*](https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf), Purdue MA 553, Fall 2009, p. 2, Theorem 2 and its corollary on the degree over $\mathbb Q$.
- Thomas W. Judson, [*Abstract Algebra: Theory and Applications, Remixed!*](https://openmathbooks.org/aatar/section-constructions.html), remixed by Oscar Levin, Annual Remixed Edition 2020, §8.1.3, Theorem 8.7 and the field-extension tower law.
