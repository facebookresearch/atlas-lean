# Ordinary generating function of a diagonal class

Let $(X,w)$ be a combinatorial class, write $c_n=|X_n|$ for the number of its objects of size $n\ge0$, and let $D$ be the diagonal class of its Cartesian square. For every $n\ge0$, the class $D$ has exactly $c_n$ objects of size $2n$ and no object of size $2n+1$. Equivalently, if $F(t)=\sum_{n\ge0}c_nt^n$ in $\mathbb Z[[t]]$, the counting series of $D$ is

$$F(t^2)=\sum_{n\ge0}c_nt^{2n}.$$

No assumption on the objects of size zero of $X$ is made: the size-zero objects of $D$ are the pairs $(x,x)$ with $w(x)=0$, so their number is $c_0$.

## Depends on

- [Diagonal class of a Cartesian square](cartesian-square-diagonal.md)
- [Counting sequence of a combinatorial class](counting-sequence.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.6.1, p. 83 (counting series of the diagonal and the relation between its counts and those of the class)](https://ac.cs.princeton.edu/home/AC.pdf).
