# Regular pairs and regular equipartitions

Let $G$ be a finite simple graph. For nonempty disjoint sets $A, B$ of vertices, $e(A, B)$ is the number of edges of $G$ with one end in $A$ and the other in $B$, and the *edge density* of the pair is $d(A, B) = e(A, B)/(|A||B|)$, a number in $[0, 1]$.

Let $\gamma > 0$. A pair $(A, B)$ of nonempty disjoint vertex sets is *$\gamma$-regular* if every $A' \subseteq A$ and $B' \subseteq B$ with $|A'| \ge \gamma |A|$ and $|B'| \ge \gamma |B|$ satisfy $|d(A', B') - d(A, B)| \le \gamma$. Such $A'$ and $B'$ are nonempty, so $d(A', B')$ is defined. For $\gamma = 1$ the only choice is $A' = A$, $B' = B$, and for $\gamma > 1$ there is none, so for $\gamma \ge 1$ every pair is $\gamma$-regular.

An *equipartition* of the vertex set of $G$ is a partition $\{V_1, \dots, V_k\}$ into $k$ classes whose sizes pairwise differ by at most $1$; $k$ is its *order*. Here the classes of a partition are nonempty (the source defines densities only for nonempty sets), so an equipartition of order $k$ of an $n$-vertex graph exists exactly when $1 \le k \le n$. An equipartition $\{V_1, \dots, V_k\}$ is *$\gamma$-regular* if all but at most $\gamma \binom{k}{2}$ of the pairs $(V_i, V_j)$ with $1 \le i < j \le k$ are $\gamma$-regular. An equipartition of order $1$ has no pairs and is $\gamma$-regular for every $\gamma > 0$. An equipartition *refines* another if each of its classes lies inside a class of the other.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Section 2.1, the definition of $e(A, B)$ and $d(A, B)$, Definition 2.1 ($\gamma$-regular pair), the definitions of an equipartition, its order and a refinement, and Definition 2.2 ($\gamma$-regular equipartition). The remarks on $\gamma \ge 1$, on the existence of equipartitions and on order $1$ are derived here.
