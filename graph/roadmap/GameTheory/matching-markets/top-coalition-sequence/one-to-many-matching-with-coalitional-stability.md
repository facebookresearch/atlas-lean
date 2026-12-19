# One-to-many matching with coalitional stability

Let $F$ be a finite set of firms and $W$ a finite set of workers. Each firm $f$ has a positive integer capacity $q_f$ and a strict utility function $\tilde u_f : 2^W \to \mathbb{R}$ (distinct sets of workers get distinct values) that is *responsive*: for every $W' \subseteq W$ and $w, w' \notin W'$, $\tilde u_f(W' \cup \{w'\}) > \tilde u_f(W' \cup \{w\})$ if and only if $\tilde u_f(\{w'\}) > \tilde u_f(\{w\})$, and $\tilde u_f(W' \cup \{w\}) > \tilde u_f(W')$ if and only if $\tilde u_f(\{w\}) > \tilde u_f(\emptyset)$. Each worker $w$ has a strict preference $\succ_w$ over $F \cup \{w\}$, where $w$ stands for being unmatched, with weak version $\succeq_w$.

A *matching* $m$ assigns each worker $m(w) \in F \cup \{w\}$ and each firm a set $m(f) \subseteq W$ with $|m(f)| \le q_f$, such that $w \in m(f)$ if and only if $m(w) = f$; write $u_f(m) = \tilde u_f(m(f))$. A *coalitional deviation* of firm $f$ with a set $W' \subseteq W$ is *feasible* if $|W'| \le q_f$ and $f \succ_w m(w)$ for every $w \in W' \setminus m(f)$, and *profitable* if $\tilde u_f(W') > u_f(m)$. A matching $m$ is *stable* if $m(w) \succeq_w w$ for every worker and no firm has a coalitional deviation that is both feasible and profitable.

## Expansion

Statement prerequisites:

None: the model uses only finite sets, strict orders and real-valued utilities.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Ce Liu, "Stability in repeated matching markets", Theoretical Economics 18 (2023), 1711–1757, Section 2.1 (stage game). <https://doi.org/10.3982/TE4898>
