# Capacity expansion in school choice

A *school-choice instance* $\Gamma = \langle S, C, \succ, q \rangle$ has a finite set $S$ of students, a finite set $C$ of schools with capacities $q_c \in \mathbb Z_{\ge 0}$, a strict order $\succ_c$ of each school over the students who apply to it, and a strict preference $\succ_s$ of each student over $C \cup \{\varnothing\}$, where $\varnothing$ is being unassigned. Student $s$'s *list* consists of the schools $s$ prefers to $\varnothing$, followed by $\varnothing$, and $E \subseteq S \times (C \cup \{\varnothing\})$ is the set of pairs $(s, c)$ with $c$ on $s$'s list. Let $r_{s,c}$ be the position of school $c$ on $s$'s list, and let $r_{s,\varnothing}$ be a given penalty for leaving $s$ unassigned.

A *matching* assigns each student $s$ one element $\mu(s)$ of its list, with at most $q_c$ students at each school $c$; write $\mu(c)$ for the students assigned to $c$. A pair $(s, c) \in E$ with $c \in C$ *blocks* $\mu$ if $c \succ_s \mu(s)$ and either $|\mu(c)| < q_c$ or $s \succ_c s'$ for some $s' \in \mu(c)$. A matching is *stable* if no pair blocks it.

For a budget $B \in \mathbb Z_{\ge 0}$ of additional seats, the *capacity expansion problem* chooses an expansion $t \in \mathbb Z_{\ge 0}^C$ and a matching $\mu$ to

$$\min_{t, \mu} \Big\{ \sum_{s \in S} r_{s, \mu(s)} \;:\; \sum_{c \in C} t_c \le B,\ \mu \text{ is stable in } \Gamma_t = \langle S, C, \succ, q + t \rangle \Big\}.$$

## Expansion

Statement prerequisites:

None: the model uses only finite sets and strict orders.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Federico Bobbio, Margarida Carvalho, Andrea Lodi, Ignacio Rios and Alfredo Torrico, "Capacity planning in stable matching", Operations Research (2026), Sections 3.1–3.2, the school-choice model and Problem 1; read in the authors' accepted manuscript. <https://doi.org/10.1287/opre.2023.0386>
