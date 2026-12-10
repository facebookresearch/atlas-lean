# Correctness of the component Walsh butterfly algorithm

Every output slot of the butterfly algorithm is the unnormalized coefficient for the input mask encoded by that slot. In particular the result is a whole column, not just a multiset of spectral values.

For $n,m\ge1$, every table $s:\mathbb F_2^n\to\mathbb F_2^m$, every output mask $v\in\mathbb F_2^m$ and every index $0\le i\lt 2^n$, let $u_i$ have coordinate $k$ equal to bit $k$ of $i$. If $A$ is the integer array returned on $(s,v)$, then

$$
A[i]=W_s(u_i,v).
$$

The value on the right is the integer signed sum, not the normalized rational correlation or its absolute value. The same statement includes $v=0$.

## Depends on

- [Butterfly algorithm for one component Walsh column](component-walsh-butterflies.md)
- [Signed mask-correlation matrix of a binary map](signed-mask-correlation-matrix.md)

## Proof depends on

- [Butterfly algorithm for one component Walsh column](component-walsh-butterflies.md)
- [Signed mask-correlation matrix of a binary map](signed-mask-correlation-matrix.md)

## Sources

- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §2.3, algorithm “Fast Fourier-Hadamard transform”, Figure 2.1 and the Walsh transform of a Boolean function.
