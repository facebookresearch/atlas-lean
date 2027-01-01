# The f-size of a rooted tree

Let $\mathcal T^*$ be the set of finite (unlabeled) rooted trees without out-degree-1 nodes, possibly multifurcating, and $f : \mathbb N \to \mathbb R_{\ge 0}$. The *$f$-size* of $T \in \mathcal T^*$ is

$$\delta_f(T) = \sum_{v \in V(T)} f(\deg(v)),$$

where $\deg(v)$ is the out-degree; it satisfies $\delta_f(T_1 \star \cdots \star T_k) = \delta_f(T_1) + \cdots + \delta_f(T_k) + f(k)$ for the tree whose root has subtrees $T_1, \dots, T_k$. (Taking $f(0) = 1$ and $f(n) = 0$ otherwise gives the number of leaves; $f \equiv 1$ gives the number of nodes.)

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)
