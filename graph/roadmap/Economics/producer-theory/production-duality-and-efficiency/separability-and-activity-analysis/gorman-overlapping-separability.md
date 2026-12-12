# Gorman overlapping separability theorem

When two overlapping groups of variables are each separable from the rest, their union, intersection and differences are separable too, and the function is additive across the three pieces of the union. Overlap thus forces additive structure.

**Setting.** Let $N=\{1,\dots,n\}$ and $f:\prod_{i\in N}X_i\to\mathbb{R}$ be continuous, where each $X_i$ is an open interval and every variable is essential. A set $S\subseteq N$ is separable if $f(x)=F(g(x_S),x_{N\setminus S})$ with $F$ strictly increasing in its first argument. Let $A,B\subseteq N$ be separable and overlap: $A\cap B$, $A\setminus B$ and $B\setminus A$ are all nonempty.

**Theorem (Gorman 1968).** Then $A\cup B$, $A\cap B$, $A\setminus B$ and $B\setminus A$ are separable, and there are continuous functions $h_1,h_2,h_3$ and $\Phi$, strictly increasing in its first argument, with

$$
f(x)=\Phi\big(h_1(x_{A\setminus B})+h_2(x_{A\cap B})+h_3(x_{B\setminus A}),\,x_{N\setminus(A\cup B)}\big).
$$

## Expansion

- Show that the aggregator of $A$ and that of $B$ can be written through a common aggregator of $A\cap B$, giving separability of the intersection and differences.
- Use the two separable representations to show that the three blocks of $A\cup B$ are mutually separable in every pair.
- Apply the Debreu-type additivity theorem for three or more mutually separable essential blocks to obtain the additive form on $A\cup B$.

## Depends on

- [Weak and strong separability](weak-separability.md)

## Proof depends on

- [Sono-Leontief separability theorem](sono-leontief-separability.md)

## Sources

- Gorman (1968), The structure of utility functions, Review of Economic Studies 35(4), 367-390: [doi:10.2307/2296766](https://doi.org/10.2307/2296766)
