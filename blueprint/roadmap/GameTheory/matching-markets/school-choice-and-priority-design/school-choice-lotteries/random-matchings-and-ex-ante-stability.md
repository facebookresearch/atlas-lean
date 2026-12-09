# Random matchings and ex ante stability in school choice

A *school-choice problem* consists of a finite set $I$ of students, a finite set $C$ of schools with quotas $q_c$, positive integers with $\sum_{c \in C} q_c = |I|$, a strict preference $P_i$ (a linear order) of each student $i$ over $C$, every school being acceptable, and a weak priority order $\succsim_c$ of each school $c$ over $I$ (reflexive, complete and transitive), with strict part $\succ_c$ and indifference part $\sim_c$.

A *random matching* is a real matrix $\rho = [\rho_{i,c}]_{i \in I, c \in C}$ with $0 \le \rho_{i,c} \le 1$, $\sum_{c \in C} \rho_{i,c} = 1$ for every student and $\sum_{i \in I} \rho_{i,c} = q_c$ for every school; it is a (deterministic) *matching* if every entry is $0$ or $1$, and $\mu_i$ then denotes the school of student $i$. A *lottery* $\lambda$ is a probability distribution over matchings; it *induces* the random matching $\rho^\lambda$ with $\rho^\lambda_{i,c} = \sum_{\mu : \mu_i = c} \lambda_\mu$, and its support is $M(\lambda) = \{\mu : \lambda_\mu > 0\}$.

A matching $\mu$ is *stable* if there are no students $i, j$ with $\mu_j \mathrel{P_i} \mu_i$ and $i \succ_{\mu_j} j$. A random matching is *ex post stable* if some lottery whose support consists of stable matchings induces it. A random matching $\rho$ causes *ex ante justified envy* of $i$ toward $j \ne i$ at $c$ if $i \succ_c j$, $\rho_{j,c} > 0$, and $\rho_{i,a} > 0$ for some school $a$ with $c \mathrel{P_i} a$; it is *ex ante stable* if it causes no ex ante justified envy. It induces *ex ante discrimination* between $i$ and $j$ at $c$ if $i \sim_c j$, $\rho_{i,c} < \rho_{j,c}$, and $\rho_{i,a} > 0$ for some $a$ with $c \mathrel{P_i} a$; it is *strongly ex ante stable* if it is ex ante stable and induces no ex ante discrimination. For a deterministic matching, ex ante stability is stability.

## Depends on

None: the model uses only finite sets, orders and real matrices.

## Proof depends on

None: a definition has no proof; the last sentence is immediate from the definitions.

## Sources

- Onur Kesten and M. Utku Ünver, "A theory of school-choice lotteries", Theoretical Economics 10 (2015), 543–595, Sections 3 and 4.1–4.2. <https://doi.org/10.3982/TE1558>
