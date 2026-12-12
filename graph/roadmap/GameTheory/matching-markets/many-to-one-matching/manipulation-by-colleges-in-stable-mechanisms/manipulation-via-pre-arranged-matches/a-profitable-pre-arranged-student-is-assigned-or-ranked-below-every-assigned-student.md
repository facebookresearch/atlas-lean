# A profitable pre-arranged student is assigned or ranked below every assigned student

Let $\varphi$ be a stable mechanism for [college-admissions markets](../college-admissions-with-responsive-preferences-and-dropping-strategies.md) and $\mu = \varphi(S, C, P, q)$. If a college $c$ and a student $s$ [manipulate $\varphi$ via pre-arrangement](pre-arranged-matches.md), then either $s \in \mu(c)$, or $c$ prefers every student of $\mu(c)$ to $s$:

$$s' \mathrel{P_c} s \quad \text{for every } s' \in \mu(c).$$

## Depends on

- [Pre-arranged matches](pre-arranged-matches.md)

## Proof depends on

None beyond the statement prerequisites.

Suppose $s \notin \mu(c)$. Then $\mu(s) \ne c$, and $c \mathrel{R_s} \mu(s)$ with a strict list gives $c \mathrel{P_s} \mu(s)$. If some $s' \in \mu(c)$ had $s \mathrel{P_c} s'$, then $s$ would be acceptable to $c$, as $s'$ is by stability, and $c$ would prefer $s$ to one of its students. So $(s, c)$ would block $\mu$, contradicting the stability of $\varphi$. Hence $s' \mathrel{P_c} s$ for every $s' \in \mu(c)$.

## Sources

- Tayfun Sönmez, "Can pre-arranged matches be avoided in two-sided matching markets?", Journal of Economic Theory 86 (1999), 148–156, Section 3.2, Theorem 2 and its proof (type-1 and type-2 manipulation); read in the author-hosted copy of the published article.
