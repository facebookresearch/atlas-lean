# Dynamic matching markets and dynamic stability

Fix finite sets $\mathcal A$ and $\mathcal B$ of agents on two sides and a horizon $T \in \mathbb N$, $T \ge 1$. An *economy* $E^T = (A_1, B_1, \dots, A_T, B_T)$ consists of pairwise disjoint arrival sets $A_t \subseteq \mathcal A$ and pairwise disjoint $B_t \subseteq \mathcal B$; write $\mathbf A_t = A_1 \cup \dots \cup A_t$ and $\mathbf B_t = B_1 \cup \dots \cup B_t$. A *period-$t$ matching* is a map $m_t$ on $\mathbf A_t \cup \mathbf B_t$ with $m_t(a) \in \{a\} \cup \mathbf B_t$, $m_t(b) \in \mathbf A_t \cup \{b\}$ and $m_t(m_t(k)) = k$. A *matching* is a tuple $m = (m_1, \dots, m_T)$ of period-$t$ matchings that is irreversible: if $m_t(a) \ne a$ then $m_s(a) = m_t(a)$ for all $s \ge t$. Given $m$, the agents who can match in period $t$ are $A(m^{t-1})$, the agents of $\mathbf A_{t-1}$ single under $m_{t-1}$ together with $A_t$, and likewise $B(m^{t-1})$; $(A(m^t), A_{t+2}, \dots, A_T)$ and $(B(m^t), B_{t+2}, \dots, B_T)$ form the *continuation economy* $E^T_{t+1}(m^t)$ of length $T - t$.

Each $a \in \mathcal A$ has a discount factor $\delta_a \in [0, 1]$ and a utility $u(a, \cdot)$ on $\mathcal B \cup \{a\}$ with $u(a, a) = 0$; each $b$ has $\delta_b$ and $v(\cdot, b)$ on $\mathcal A \cup \{b\}$ with $v(b, b) = 0$. For $a \in A(m^{t-1})$, let $t_m(a)$ be the first period $s \ge t$ with $m_s(a) \ne a$, or $T$ if there is none; $a$'s payoff at date $t$ is $U_t(a, m) = \delta_a^{\,t_m(a) - t}\, u(a, m_T(a))$, and $V_t(b, m)$ is defined symmetrically. When $T = 1$, $m$ is *stable* if $U_1(a, m) \ge 0$ and $V_1(b, m) \ge 0$ for all agents and no pair $(a, b) \in A_1 \times B_1$ has $u(a, b) > U_1(a, m)$ and $v(a, b) > V_1(b, m)$.

Dynamic stability is defined by recursion on the length: $D_T(E^T)$ is the set of *dynamically stable* matchings of $E^T$, defined from the correspondences $D_t$ for lengths $t < T$. For a matching $m$ and period $t$, the period-$t$ matching $m_t$ is *stable among those who match in period $t$* if its restriction to the agents of $A(m^{t-1}) \cup B(m^{t-1})$ that $m_t$ matches is stable in the one-period economy they form. For an agent $k$ who can match in period $t$, $M^D(k, m^{t-1})$ is the set of matchings $\tilde m$ that coincide with $m$ through period $t - 1$ and satisfy (i) $\tilde m_t(k) = k$, (ii) $(\tilde m_s)_{s = t+1}^T$ coincides, for the agents not matched by the end of period $t$, with an element of $D_{T-t}(E^T_{t+1}(\tilde m^t))$ (vacuous when $t = T$), and (iii) $\tilde m_t$ is stable among those who match in period $t$. Then $m$ is *dynamically stable* for $E^T$ if for every period $t$:

- (D1) every $a \in A(m^{t-1})$ has some $\tilde m \in M^D(a, m^{t-1})$ with $U_t(a, m) \ge U_t(a, \tilde m)$;
- (D2) every $b \in B(m^{t-1})$ has some $\tilde m \in M^D(b, m^{t-1})$ with $V_t(b, m) \ge V_t(b, \tilde m)$;
- (D3) no pair $(a, b) \in A(m^{t-1}) \times B(m^{t-1})$ has $u(a, b) > U_t(a, m)$ and $v(a, b) > V_t(b, m)$.

For $T = 1$, $D_1$ is the set of stable matchings.

In (D3) the source writes the set of pairs as $A(m^{t-1}) \cup B(m^{t-1})$; its explanation of the condition, pairs of agents present at the same time who prefer each other, makes the intended set the product $A(m^{t-1}) \times B(m^{t-1})$, as stated here.

## Expansion

Statement prerequisites:

None: the model uses only finite sets, finite sequences of maps and real-valued utilities.

Proof prerequisites:

None: a definition has no proof; the reduction for $T = 1$ is immediate, as the source notes, because condition (ii) is vacuous there.

## Sources

- Laura Doval, "Dynamically stable matching", Theoretical Economics 17 (2022), 687–724, Definitions 1–6 and equation (1) (Sections 2–3). <https://doi.org/10.3982/TE4187>
