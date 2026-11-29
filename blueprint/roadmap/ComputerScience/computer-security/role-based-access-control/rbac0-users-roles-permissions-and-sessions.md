# The RBAC$_0$ model: users, roles, permissions and sessions

Let $U$, $R$, $P$, $S$ and $T$ be sets of users, roles, permissions, sessions and snapshots, the instants at which the sessions are observed. An RBAC$_0$ model over them consists of:

- a many-to-many user-to-role assignment relation $UA \subseteq U \times R$ and a many-to-many permission-to-role assignment relation $PA \subseteq P \times R$;
- a function $\mathit{user} : S \to U$ mapping each session $s$ to the single user $\mathit{user}(s)$ who owns it, the same at every snapshot, so constant for the lifetime of the session;
- for each snapshot $t \in T$ and session $s \in S$, a set $\mathit{roles}_t(s) \subseteq R$ of roles active in $s$ at $t$, which can change from one snapshot to another,

such that every active role is assigned to the session's user: $\mathit{roles}_t(s) \subseteq \{r \mid (\mathit{user}(s), r) \in UA\}$ for every snapshot $t$ and session $s$.

## Remarks

Permissions are uninterpreted symbols; a session plays the part of a subject in the access-control literature, and a user may have several sessions active at once. The permissions that a session holds at a snapshot, those of its active roles, are not part of this definition.

## Sources

- R. S. Sandhu, E. J. Coyne, H. L. Feinstein and C. E. Youman, "Role-based access control models", *IEEE Computer* 29(2):38–47, 1996, copy at <https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>: Section 4.1, Definition 1 (RBAC$_0$).
