# Desire for commitment decomposes the positive states

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus). Expected-utility functions on $\Delta(B)$ are identified with vectors in $\mathbb R^B$, and $\mathbf 1$ is the expected-utility function with value $1$ everywhere. Suppose $\succsim$ is represented by

$$V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta)$$

for expected-utility functions $w_1, \dots, w_I$ and $v_1, \dots, v_J$ with $I \ge 1$. Define $u(\beta) = V(\{\beta\})$, so $u = \sum_i w_i - \sum_j v_j$. Suppose $\succsim$ satisfies *desire for commitment*: every menu $x$ contains some $\alpha$ with $\{\alpha\} \succsim x$.

**Lemma.** There are scalars $a_i \ge 0$ and $c_i$ for $i = 1, \dots, I$, and $b_{ij} \ge 0$ for $i = 1, \dots, I$ and $j = 1, \dots, J$, such that $\sum_i a_i = 1$, $\sum_i b_{ij} = 1$ for every $j$, and

$$w_i = a_i u + \sum_{j=1}^{J} b_{ij} v_j + c_i \mathbf 1 \qquad \text{for every } i.$$

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Strict separation of a point from a closed convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix D, Lemma 6 and its proof.
    - The page states the lemma with nonnegative coefficients $a_i$ and $b_{ij}$, the form obtained by the source's separation argument.
    - The proof of Theorem 2 that follows uses the set of $i$ with $a_i > 0$, and the proof of Theorem 4 treats $a_1 = 0$. Both read the lemma as allowing zero coefficients.
    - The page assumes $I \ge 1$; without it $\sum_i a_i = 1$ has no solution.
