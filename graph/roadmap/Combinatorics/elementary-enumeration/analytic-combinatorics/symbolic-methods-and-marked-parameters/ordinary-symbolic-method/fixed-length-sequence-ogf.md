# Ordinary generating function of fixed-length sequences

Let $(X,w)$ be a combinatorial class with counting series $F(t)=\sum_{n\ge0}|X_n|\,t^n$ in $\mathbb Z[[t]]$. For every integer $k\ge0$, the class of sequences of length $k$ over $X$ has counting series $F(t)^k$ in $\mathbb Z[[t]]$. For $k=0$ this is the constant series $1$, for the empty tuple. The rule holds also when $X$ has objects of size zero.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Sequence class of fixed length](fixed-length-sequence-construction.md)

## Proof depends on

- [Ordinary generating function of a Cartesian product](cartesian-product-ogf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: [Theorem I.1, proof, "Cartesian product" (the derivation extends to an arbitrary number of factors) and "Sequence construction" (the summands $1$, $B(z)$, $B(z)^2$, $\ldots$), p. 28](https://ac.cs.princeton.edu/home/AC.pdf).
