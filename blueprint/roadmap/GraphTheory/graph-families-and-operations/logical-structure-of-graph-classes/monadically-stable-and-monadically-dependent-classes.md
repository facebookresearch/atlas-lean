# Stable, dependent, monadically stable and monadically dependent classes

Let $\mathcal C$ be a class of structures in a fixed signature, and let $\varphi(\bar x;\bar y)$ be a first-order formula with its free variables split into two tuples. The bounds below may depend on the formula and its split, but not on the member of $\mathcal C$.

- The formula is *stable* in $\mathcal C$ if some $k\ge 1$ rules out the order pattern: no $M\in\mathcal C$ has tuples $\bar a_1,\ldots,\bar a_k$ and $\bar b_1,\ldots,\bar b_k$ such that $M\models\varphi(\bar a_i;\bar b_j)$ exactly when $i<j$ for all $1\le i,j\le k$.
- The formula is *dependent* (or *NIP*) in $\mathcal C$ if some $k\ge 1$ rules out the independence pattern: no $M\in\mathcal C$ has tuples $\bar a_1,\ldots,\bar a_k$ and a tuple $\bar b_J$ for every $J\subseteq\{1,\ldots,k\}$ such that $M\models\varphi(\bar a_i;\bar b_J)$ exactly when $i\in J$, for every $i$ and $J$.

The class is *stable*, respectively *dependent*, if every partitioned formula is stable, respectively dependent, in it. A *unary expansion* of $\mathcal C$ is a class in a fixed signature extended by unary predicates and possibly constants, whose members reduce to members of $\mathcal C$ on forgetting the added symbols. The class $\mathcal C$ is *monadically stable*, respectively *monadically dependent* (or *monadically NIP*), if every unary expansion is stable, respectively dependent. For graphs, the new predicates name arbitrary vertex sets.

## Depends on

## Proof depends on

## Sources

- J. Gajarský et al., [“Flipper Games for Monadically Stable Graph Classes”](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.128/LIPIcs.ICALP.2023.128.pdf), ICALP 2023, §2, “Stability and dependence,” pp. 128:7–128:8.
