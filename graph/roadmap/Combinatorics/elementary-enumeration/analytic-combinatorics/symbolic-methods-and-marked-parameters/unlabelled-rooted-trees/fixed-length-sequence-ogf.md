# Counting series of fixed-length sequences

Let $(X,w)$ be a combinatorial class with counting series $F(t)=\sum_{n\ge0}|X_n|\,t^n$ in $\mathbb Z[[t]]$, and let $k\ge0$ be an integer. The class $\operatorname{SEQ}_k(X)$ has as objects the ordered $k$-tuples $(x_1,\ldots,x_k)$ of objects of $X$, repetitions allowed, and gives such a tuple the size $w(x_1)+\cdots+w(x_k)$; for $k=0$ its only object is the empty tuple, of size $0$. It is the $k$-fold Cartesian product of $X$ with itself. Its counting series is

$$\sum_{n\ge0}|\operatorname{SEQ}_k(X)_n|\,t^n=F(t)^k .$$

Equivalently, for every $n\ge0$ the number of $k$-tuples of total size $n$ is $[t^n]F(t)^k$. No hypothesis on objects of size zero is made.

## Depends on

- [Cartesian product of combinatorial classes](../ordinary-symbolic-method/cartesian-product.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)

## Proof depends on

- [Ordinary marked series of a Cartesian product](../marked-generating-functions/marked-cartesian-product.md)
- [Specialising a marked series to size counts](../marked-generating-functions/forgetting-marks.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.1, neutral class, p. 24; §I.2.2, Theorem I.1, Cartesian product, p. 27](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.2, equation (27), p. 31](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.6.1, Theorem I.3 and its proof (sequence case), p. 84](https://ac.cs.princeton.edu/home/AC.pdf).
