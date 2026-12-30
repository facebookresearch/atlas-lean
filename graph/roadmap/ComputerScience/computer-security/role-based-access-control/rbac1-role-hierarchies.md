# The RBAC$_1$ model: role hierarchies

As in [RBAC$_0$](rbac0-users-roles-permissions-and-sessions.md), let $U,R,P,S,T$ be sets of users, roles, permissions, sessions and snapshots. An RBAC$_1$ model has direct assignments $UA\subseteq U\times R$ and $PA\subseteq P\times R$, a fixed owner $\mathit{user}(s)\in U$ for each session $s\in S$, and a role hierarchy $RH$, a partial order on $R$ written $j\le r$ when $j$ is junior to or equal to $r$.

The set $\mathit{roles}_t(s)$ of active roles can vary with the snapshot $t\in T$. For every $t$ and $s$ it must satisfy

$$
\mathit{roles}_t(s)\subseteq
\{r\in R:\exists r'\in R,\ (\mathit{user}(s),r')\in UA\ \text{and}\ r\le r'\}.
$$

For every snapshot $t$, session $s$ and permission $p\in P$, membership in the effective permission set is characterized by

$$
p\in\mathit{permissions}_t(s)
\quad\Longleftrightarrow\quad
\exists r\in\mathit{roles}_t(s),\ \exists j\in R,\ (p,j)\in PA\ \text{and}\ j\le r.
$$

The union of inherited permissions runs over active roles, not all roles the owner is authorized to activate. Equality is allowed in both order comparisons.

## Sources

- R. S. Sandhu, E. J. Coyne, H. L. Feinstein and C. E. Youman, "Role-based access control models", *IEEE Computer* 29(2):38–47, 1996, copy at <https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>: Section 4.2, "Role hierarchies", Definition 2 (RBAC$_1$) (not read; unverified).
