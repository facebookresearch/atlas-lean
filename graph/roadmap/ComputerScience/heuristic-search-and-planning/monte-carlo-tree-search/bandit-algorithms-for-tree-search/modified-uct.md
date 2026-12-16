# Modified UCT

Let $D \ge 1$ and $0 < \beta < 1$, let $N = 2^{D+1} - 1$, and for $n \ge 1$ let

$$
\beta_n = \frac{\beta}{2N\, n(n+1)}.
$$

For $0 \le d \le D$ let

$$
k_d = \frac{1 + \sqrt 2}{\sqrt 2}\big((1 + \sqrt 2)^{D-d} - 1\big), \qquad k'_d = \frac{3^{D-d} - 1}{2}.
$$

Modified UCT is the [bandit tree search](bandit-tree-search.md) on the binary tree of depth $D$ whose bound of a node
$i$ of depth $d$ visited $n_i \ge 1$ times is

$$
B_i = X_{i,n_i} + (k_d + 1) \sqrt{\frac{\log(1/\beta_{n_i})}{2 n_i}} + \frac{k'_d}{n_i}.
$$

At a leaf, $k_D = k'_D = 0$. The bound of a node uses its own count only, not that of its parent.

## Depends on

- [Bandit tree search on a binary tree](bandit-tree-search.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

None. This page is a definition.

## Remarks

The source's claims beyond the statement above. Coquelin and Munos contrast these bounds with those of UCT, in which
the bound of a node $i$ is $X_{i,n_i} + \sqrt{2 \log(p)/n_i}$ with $p$ the number of visits of its parent: the rewards
seen at a node are not independent draws from one law, as the leaves reached below it change with the choices made
there, so UCT's bounds need not exceed the values of the nodes (equation (1), p. 2, and Section 2, p. 4). The
coefficients $k_d$ and $k'_d$ grow with the remaining depth $D - d$, which makes the bounds of modified UCT exceed the
values of all nodes with high probability; the price is that the search does not adapt to smoothness in the tree, such
as branches whose leaves all have the same value (Section 3, p. 5). The source states this last point without proof.

## Sources

- P.-A. Coquelin and R. Munos, "Bandit algorithms for tree search", in *Proceedings of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007)*, Vancouver, 2007; the version read is the HAL deposit, cited by the pages of its PDF file, whose first page is HAL's cover, <https://inria.hal.science/inria-00150207v1>: Section 3, the bound (4) and the coefficients (5) (p. 5). The source takes $\beta > 0$; the page takes $\beta < 1$, the range in which its regret bound says something.
- P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, INRIA research report RR-6141, 2007, cited by its printed pages, <https://inria.hal.science/inria-00136198v2>, also arXiv:cs/0703062: Section 3, the bound (3) and the coefficients (4) (p. 7), with $\sqrt{2 \log(1/\beta_{n_i})/n_i}$ in place of the conference version's term.
