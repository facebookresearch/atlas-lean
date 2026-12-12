# Arithmetic cost of one component Walsh transform

The butterfly stages use exactly $n2^n$ integer additions and subtractions in total, independent of the values of the S-box or the chosen output mask.

For $n,m\ge1$, fix a lookup table $s:\mathbb F_2^n\to\mathbb F_2^m$ and an output mask $v\in\mathbb F_2^m$. Start the count after initializing the column of signs. Run the literal butterfly stages without shortcuts; charge one unit for each integer addition or subtraction, including operations with zero. Then

$$
\text{total arithmetic cost of the stages}=n2^n.
$$

This is one combined count for one mask. It excludes reading the input, forming the initial signs, indexing, allocation and memory traffic. It is not a bit-complexity bound.

## Depends on

- [Butterfly algorithm for one component Walsh column](component-walsh-butterflies.md)

## Proof depends on

- [Butterfly algorithm for one component Walsh column](component-walsh-butterflies.md)

## Sources

- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §2.3, algorithm “Fast Fourier-Hadamard transform” and its operation count after Figure 2.1.
