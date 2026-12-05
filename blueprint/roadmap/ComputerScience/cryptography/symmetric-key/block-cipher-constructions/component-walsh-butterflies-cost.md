# Arithmetic cost of one component Walsh transform

The butterfly stages use exactly $n2^n$ integer additions and subtractions in total, independent of the values of the S-box or the chosen output mask.

For $n,m\ge1$ and any legal input to the component Walsh algorithm, count exactly one operation for each execution of $P+Q$ and one for each execution of $P-Q$, including operations with zero. With one completed transform, the ordered pair (additions, subtractions) is

$$
\bigl(n2^{n-1},\;n2^{n-1}\bigr).
$$

This is the literal staged algorithm without shortcuts, for one mask. The counter excludes input reads, the computation of the initial parity signs, indexing, allocation and memory traffic. It is not a bound on bit complexity for arbitrary integer arithmetic.

## Depends on

- [Butterfly algorithm for one component Walsh column](component-walsh-butterflies.md)

## Proof depends on

- [Butterfly algorithm for one component Walsh column](component-walsh-butterflies.md)

## Sources

- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §2.3, algorithm “Fast Fourier-Hadamard transform” and its operation count after Figure 2.1.
