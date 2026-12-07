# Local modification theorem for DAG models

This page asks when two DAG graphical models whose graphs differ only on one small piece give the same family of distributions on the observed variables, so that a local change of the graph can be checked by looking at that piece alone.

**DAG model.** Let $G = (V,D)$ be a DAG with a random variable $X_v$, with values $x_v$, at each vertex $v \in V$. For a set $S \subseteq V$, write $x_S = (x_s : s \in S)$, and let $\mathrm{pa}(v)$ be the set of parents of $v$. The DAG model on $G$ is the family of joint distributions $p(x) = \prod_{v \in V} p(x_v \mid x_{\mathrm{pa}(v)})$, where each conditional $p(x_v \mid x_{\mathrm{pa}(v)})$ ranges over a given family of conditional distributions. The distributions on the observed variables are obtained by summing over the states of the hidden variables.

**Local structure.** Disjoint sets $A, B, C \subseteq V$ form a local structure $(A,B,C)$ in $G$ if every edge $i \to b$ with $b \in B$ has $i \in A \cup B$, every edge $b \to i$ with $b \in B$ has $i \in B \cup C$, every edge $i \to c$ with $c \in C$ has $i \in A \cup B \cup C$, and no directed path starts at a vertex of $C$ and ends at a vertex of $A$. The induced conditional of $X_C$ given $X_A$ is $p(x_C \mid x_A) = \sum_{x_B} \prod_{i \in B \cup C} p(x_i \mid x_{\mathrm{pa}(i)})$.

**Local modification.** Let $(A,B,C)$ be a local structure in $G$ and let $V' = V \setminus (A \cup B \cup C)$. A DAG $G'$ on the vertex set $V' \cup A \cup B' \cup C$ is a local modification of $G$ if $(A,B',C)$ is a local structure in $G'$, the two graphs have the same edges between vertices of $V' \cup A$, and they have the same edges from vertices of $C$ to vertices of $V'$. Then the two DAGs differ only in the local structure $(A,B,C)$ versus $(A,B',C)$. The other conditionals are the $p(x_v \mid x_{\mathrm{pa}(v)})$ with $v$ outside $B \cup C$ in $G$ and outside $B' \cup C$ in $G'$; these vertices and their parent sets are the same in both graphs.

**Theorem.** If two DAGs differ only in a local structure $(A,B,C)$ versus $(A,B',C)$ (hidden vertices $B$, $B'$ between parents $A$ and children $C$), the induced families of conditionals $p(x_C \mid x_A)$ coincide, and every other conditional family is shared, then the two DAG models give the same family of distributions on the observed variables.

## Sources

- S. Sullivant, "Phylogenetic network models as graphical models", *Bulletin of Mathematical Biology* 88(8) (2026), 136, Theorem 4.4, <https://doi.org/10.1007/s11538-026-01695-3> (preprint arXiv:2507.23056).
