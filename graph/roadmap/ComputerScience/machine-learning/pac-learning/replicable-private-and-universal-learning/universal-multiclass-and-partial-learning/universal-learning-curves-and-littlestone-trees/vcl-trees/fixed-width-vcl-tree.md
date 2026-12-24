# Shattering a fixed-width VCL tree

Let $X$ be a set, $H\subseteq\{0,1\}^X$ and $k$ a nonnegative integer. Let the depth
$d$ be a nonnegative integer or $\infty$. At each level $s<d$, a **$k$-VCL tree**
assigns a tuple $x_u=(x_u^j)_{0\le j<k}\in X^k$ to each list $u$ of $s$ binary
words of length $k$. The root has the empty list as its address. Each node at
level $s<d$ has $2^k$ outgoing edges with distinct labels in $\{0,1\}^k$; taking
an edge appends its label to the address.

The class $H$ **shatters** this tree if for every finite path from the root with
labels $y_0,\ldots,y_{t-1}$ and $t\le d$, some $h\in H$ satisfies

$$
h(x_u^j)=(y_s)_j \qquad (0\le s<t,\ 0\le j<k,\ u=(y_0,\ldots,y_{s-1})).
$$

The same $h$ must work along the path but may vary between paths. The empty path
requires $H\ne\varnothing$, even at depth zero. At width zero there is just one
edge label, the empty word, and there are no coordinates to test.

## Sources

- O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained Distribution-Dependent Learning Curves*, [COLT 2023](https://proceedings.mlr.press/v195/bousquet23a/bousquet23a.pdf), Notation 11 and Definitions 19 and 21, pp. 14–15; [arXiv:2208.14615v2](https://arxiv.org/pdf/2208.14615v2), Notation 2.1 and Definitions 2.9 and 2.11, pp. 9–11. The authors use positive width, include the terminal level at finite depth and test only positive path lengths. Here width zero is allowed, terminal tuples are omitted and the empty path is tested.
