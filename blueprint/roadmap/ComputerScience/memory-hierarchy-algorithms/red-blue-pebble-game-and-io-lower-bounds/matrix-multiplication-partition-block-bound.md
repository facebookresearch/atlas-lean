# The S-combination number of matrix multiplication

For classical matrix multiplication, Hong and Kung's $S$-combination number $H(S)$ is $O(S^{3/2})$.

Consider the problem of evaluating multivariate polynomial expressions $y_1, \dots, y_m$ in indeterminates $x_1, \dots, x_n$, each a sum of distinct terms. For a set $X$ of $x_i$'s or products of $x_i$'s and an output $y$, let $h(y, X)$ be the number of terms of $y$ that can be obtained from $X$ directly or by multiplying elements of $X$, and for a set $Y$ of outputs let $h(Y, X) = \sum_{y \in Y} h(y, X)$. The **$S$-combination number** is

$$
H(S) = \max \{ h(Y, X) : |Y| \le S,\ |X| \le S \}.
$$

**Theorem (Hong–Kung, Lemma 6.1).** For matrix-matrix multiplication, with outputs the entries $C_{ij} = \sum_{k} A_{ik} B_{kj}$ of $C = AB$ and indeterminates the entries of $A$ and $B$, $H(S) = O(S^{3/2})$.

## Proof sketch

In the proof of Lemma 6.1, Hong and Kung fix a set $W$ of at most $S$ entries of $A$ and $B$ and split the entries of $A$ in $W$ into two classes, then count, for each class, the products $A_{ik} B_{kj}$ that $W$ allows.

## Depends on

None.

## Proof depends on

None.

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 6, the definition of the $S$-combination number and Lemma 6.1.
