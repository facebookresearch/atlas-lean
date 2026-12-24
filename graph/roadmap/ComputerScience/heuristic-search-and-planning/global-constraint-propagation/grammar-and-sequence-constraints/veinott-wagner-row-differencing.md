# Row differencing turns consecutive signed blocks into an incidence matrix

Let $m,d\ge 1$ be integers, $A\in\mathbb R^{m\times d}$, and $b\in\mathbb R^m$. For each column $j\in\{1,\ldots,d\}$, suppose that there are indices $1\le p_j\le q_j\le m$ and a sign $\varepsilon_j\in\{-1,1\}$ such that the entries in rows $p_j,\ldots,q_j$ all equal $\varepsilon_j$ and every other entry is zero. Write $a_r$ for row $r$ of $A$ and $b_r$ for entry $r$ of $b$, and set $a_0=a_{m+1}=0$ and $b_0=b_{m+1}=0$. For $1\le r\le m+1$, set row $r$ of $A'$ to $a_r-a_{r-1}$ and entry $r$ of $b'$ to $b_r-b_{r-1}$, using the original rows and entries for every difference.

Then $Ax=b$ and $A'x=b'$ have the same solutions $x\in\mathbb R^d$, and hence the same integral solutions. Moreover, column $j$ of $A'$ has $\varepsilon_j$ in row $p_j$, $-\varepsilon_j$ in row $q_j+1$, and zeros elsewhere. Thus $A'$ is the node–arc incidence matrix of the directed multigraph on vertices $1,\ldots,m+1$ with one arc per column, directed from its $+1$ row to its $-1$ row. In this convention an arc contributes $+1$ at its tail and $-1$ at its head; distinct columns give distinct arcs even if their endpoints agree.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. J. Maher, N. Narodytska, C.-G. Quimper and T. Walsh, "Flow-based propagators for the SEQUENCE and related global constraints", Principles and Practice of Constraint Programming – CP 2008, Lecture Notes in Computer Science 5202 (2008), 159–174, doi:10.1007/978-3-540-85958-1_11; arXiv:0909.4452v1, §4, p. 4, consecutive-ones matrix transformation.
