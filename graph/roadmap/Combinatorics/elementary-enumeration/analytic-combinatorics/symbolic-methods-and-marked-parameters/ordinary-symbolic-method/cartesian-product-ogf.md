# Ordinary generating function of a Cartesian product

Let $(X,w_X)$ and $(Y,w_Y)$ be combinatorial classes, with counting series $F_X(t)=\sum_{j\ge0}|X_j|\,t^j$ and $F_Y(t)=\sum_{j\ge0}|Y_j|\,t^j$ in $\mathbb Z[[t]]$. For every $n\ge0$, the layer of size $n$ of the Cartesian product class has

$$|(X\times Y)_n|=\sum_{k=0}^{n}|X_k|\,|Y_{n-k}|,$$

so the counting series of $X\times Y$ is the product $F_X(t)\,F_Y(t)$ in $\mathbb Z[[t]]$. Either class may contain objects of size zero: the sum is finite, so the layers of the product are finite.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Cartesian product of combinatorial classes](cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009: [Definition I.6 and Eqs. (11)–(14), p. 23 (the convolution relation and the product of generating functions)](https://ac.cs.princeton.edu/home/AC.pdf); [Theorem I.1, proof, "Cartesian product", p. 28](https://ac.cs.princeton.edu/home/AC.pdf).
