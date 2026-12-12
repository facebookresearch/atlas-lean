# Sequence class of fixed length

For a combinatorial class $(X,w)$ and an integer $k\ge0$, the class of sequences of length $k$ over $X$ has as objects the ordered $k$-tuples $(x_1,\ldots,x_k)$ with every $x_i\in X$, and the tuple $(x_1,\ldots,x_k)$ has size $w(x_1)+\cdots+w(x_k)$, the empty sum being $0$. For $k=0$ there is exactly one object, the empty tuple, of size $0$. For $k=1$ the class is $X$ with its own size, and for $k\ge2$ it is the $k$-fold Cartesian product $X\times\cdots\times X$, with a tuple $(x_1,\ldots,x_k)$ standing for the nested pair $((x_1,\ldots,x_{k-1}),x_k)$. Objects of $X$ of size zero are allowed. Each size layer is finite: the entries of a tuple of size $n$ have size at most $n$, and $X$ has finitely many objects of size at most $n$.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Cartesian product of combinatorial classes](cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.1, pp. 25–26 (the sequence class as the sum of the neutral class and the products $B$, $B\times B$, $B\times B\times B$, $\ldots$, and the size of a sequence)](https://ac.cs.princeton.edu/home/AC.pdf).
