# Double counting the families of a given type

Let $X$ be a finite set, $I$ a finite set
of positive integers, $x : I \to \mathbb{N}$ and $j \in I$ with $x_j \ne 0$, and write $D(Y, y)$ for
the number of families of disjoint blocks of a finite set $Y$ of type $y$. Then

$$D(X, x) \cdot x_j = \sum_{S \subseteq X,\ |S| = j} D(X \setminus S, x - e_j),$$

where $x - e_j$ has one block of size $j$ fewer than $x$: both sides count the families of type $x$
with one of their blocks of size $j$ chosen.
