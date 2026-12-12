# Counting series of a sequence class by length

Let $(X,w)$ be a combinatorial class without objects of size zero, with counting series $F(t)=\sum_{n\ge0}|X_n|\,t^n$ in $\mathbb Z[[t]]$, and let $\mathrm{SEQ}(X)$ be the class of all finite lists over $X$, of every length including the empty list, with the size of a list the sum of the sizes of its entries. Then every list of size $n$ has length at most $n$, and for every $n\ge0$

$$|\mathrm{SEQ}(X)_n|=\sum_{k=0}^{n}[t^n]\,F(t)^k,\qquad [t^n]\,F(t)^k=0\ \text{ for } k>n.$$

So the counting series of $\mathrm{SEQ}(X)$ is the sum $\sum_{k\ge0}F(t)^k$ in $\mathbb Z[[t]]$, taken coefficient by coefficient: for each $n$, only the terms with $k\le n$ contribute. Equivalently, the family $(F^k)_{k\ge0}$ is summable in the coefficient topology of $\mathbb Z[[t]]$, with $\mathbb Z$ discrete, and the counting series of $\mathrm{SEQ}(X)$ is its sum. The hypothesis on size zero is what makes each layer of $\mathrm{SEQ}(X)$ finite.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Sequence construction for unlabelled classes](sequence-construction.md)
- [Sequence class of fixed length](fixed-length-sequence-construction.md)

## Proof depends on

- [Ordinary generating function of fixed-length sequences](fixed-length-sequence-ogf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: [§I.2.1, p. 25 (the sequence class as an infinite sum of the products $B\times\cdots\times B$, which is a class with finite layers if and only if $B$ has no object of size $0$)](https://ac.cs.princeton.edu/home/AC.pdf); [Theorem I.1, proof, "Sequence construction", p. 28 ($A=\{\epsilon\}+B+(B\times B)+\cdots$ and $A(z)=1+B(z)+B(z)^2+\cdots$)](https://ac.cs.princeton.edu/home/AC.pdf).
