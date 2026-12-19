# Ordinary generating function of a Cartesian product

Let $(X,w_X)$ and $(Y,w_Y)$ be combinatorial classes, with counting series $F_X(t)=\sum_{j\ge0}|X_j|\,t^j$ and $F_Y(t)=\sum_{j\ge0}|Y_j|\,t^j$ in $\mathbb Z[[t]]$. For every $n\ge0$, the number of objects of size $n$ in the Cartesian product class is

$$|(X\times Y)_n|=\sum_{k=0}^{n}|X_k|\,|Y_{n-k}|,$$

so the counting series of $X\times Y$ is the product $F_X(t)\,F_Y(t)$ in $\mathbb Z[[t]]$. Either class may contain objects of size zero: the sum is finite, so the layers of the product are finite.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Cartesian product of combinatorial classes](cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.1, Definition I.6, p. 23, Eq. (13) (the convolution relation $A_n=\sum_{k=0}^nB_kC_{n-k}$) and Eq. (14) (the product of the two series, $A(z)=B(z)\cdot C(z)$), with Eqs. (11)–(12) (pairs and their additive size)](https://ac.cs.princeton.edu/home/AC.pdf); [§I.2.2, Theorem I.1, proof, "Cartesian product", p. 28 (the convolution (13) and the product rule again, and the remark that the derivation extends to an arbitrary number of factors); the theorem itself is on p. 27](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
