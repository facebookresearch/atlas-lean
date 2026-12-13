# Division inflow term of the generator

For a function $G$ of two traits and a function $u$
of labelled configurations of $n$ cells with traits $x_1, \dots, x_n$, the sum over ordered pairs
$i \ne j$ of labels of
$G(x_i, x_j)\,u(\langle n - 1, (0, \text{the other } n - 2 \text{ traits})\rangle)$, and $0$ on
configurations of fewer than $2$ cells. The source writes this term as

$$2\sum_{\{x, y\} \subset \gamma} G(x, y)\,u(\gamma \setminus \{x, y\} \cup 0),$$

a sum over unordered pairs; here the pairs $(i, j)$ and $(j, i)$ are separate terms. It is the
density flowing into $\gamma$ when a cell of $\gamma \setminus \{x, y\} \cup 0$ at trait $0$
divides into daughters with traits $x$ and $y$.

## Sources

- Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formulas (3.20) and (3.22) (the operator $B_1$), <https://arxiv.org/abs/2003.09342>.
