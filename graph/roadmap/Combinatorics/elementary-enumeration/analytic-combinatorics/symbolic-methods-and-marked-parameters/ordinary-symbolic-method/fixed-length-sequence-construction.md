# Sequence class of fixed length

For a combinatorial class $(X,w)$ and an integer $k\ge0$, the class of sequences of length $k$ over $X$ has as objects the ordered $k$-tuples $(x_1,\ldots,x_k)$ with every $x_i\in X$, and the tuple $(x_1,\ldots,x_k)$ has size $w(x_1)+\cdots+w(x_k)$, the empty sum being $0$. For $k=0$ there is exactly one object, the empty tuple, of size $0$. For $k=1$ the class is $X$ with its own size, and for $k\ge2$ it is the $k$-fold Cartesian product $X\times\cdots\times X$, with a tuple $(x_1,\ldots,x_k)$ standing for the nested pair $((x_1,\ldots,x_{k-1}),x_k)$. Objects of $X$ of size zero are allowed. Each size layer is finite: the entries of a tuple of size $n$ have size at most $n$, and $X$ has finitely many objects of size at most $n$.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Cartesian product of combinatorial classes](cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.1, "Sequence construction", p. 25 (the class $\mathrm{SEQ}(B)=\{\epsilon\}+B+(B\times B)+(B\times B\times B)+\cdots$, that is, the tuples $(\beta_1,\ldots,\beta_\ell)$ with $\ell\ge0$, the neutral structure being $\ell=0$) and p. 26 (the size $|\alpha|=|\beta_1|+\cdots+|\beta_\ell|$)](https://ac.cs.princeton.edu/home/AC.pdf); [§I.2.2, "Restricted constructions", p. 30, Eq. (26) and the display after it ($\mathrm{SEQ}_k(B):=B\times\cdots\times B\equiv B^k$)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
