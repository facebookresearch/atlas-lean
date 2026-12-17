# Lossy binary BVASS reachability is equivalent to leaf coverability

Fix a binary branching VASS of dimension $d$ with state set $Q$, a root state $q_r\in Q$, and allowed leaf states $L\subseteq Q$. A loss is a unary step from parent $(q,v)$ to child $(q,v-e_i)$, where $1\le i\le d$, $e_i$ has coordinate $i$ equal to one and all other coordinates zero, and $v_i>0$. There is a deduction tree rooted at $(q_r,\mathbf 0)$ with zero-vector leaves in $L$, allowing losses in addition to the given unary and split rules, if and only if there is a deduction tree with the same root that uses only the given rules and whose leaves have states in $L$ but may carry arbitrary vectors in $\mathbb N^d$.

## Depends on

- [Deduction trees for binary branching VASS](binary-bvass-deduction-trees.md)

## Proof depends on

None.

## Sources

- R. Lazić and S. Schmitz, "Non-Elementary Complexities for Branching VASS, MELL, and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015), arXiv:1401.6785v3, Sections 3.2.2 and 3.3–3.3.2.
