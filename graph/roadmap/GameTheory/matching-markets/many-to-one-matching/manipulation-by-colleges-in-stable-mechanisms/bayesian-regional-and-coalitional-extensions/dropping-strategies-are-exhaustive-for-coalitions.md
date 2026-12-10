# Dropping strategies are exhaustive for coalitions

Let $\varphi$ be a stable mechanism for [college-admissions markets](../college-admissions-with-responsive-preferences-and-dropping-strategies.md), $(P, q)$ the true lists and quotas, $\bar C$ a [coalition](coalitions-of-colleges-and-joint-manipulation.md), and $\mu$ the outcome of some joint report of $\bar C$ with quotas $1 \le \tilde q_c \le q_c$. For $c \in \bar C$ let $A_c = \{s \in \mu(c) : s \mathrel{P_c} \varnothing\}$, and let $P'_c$ list the students of $A_c$ in their $P_c$ order and declare every other student unacceptable. Then $(P'_c, q_c)_{c \in \bar C}$ is a dropping strategy of $\bar C$ and, with $P' = (P'_{\bar C}, P_{-\bar C})$,

$$\varphi(P', q)(c) \succeq_c \mu(c) \quad \text{for every } c \in \bar C.$$

So whatever a coalition's members gain by a joint report, they gain at least as much by a dropping strategy.

## Depends on

- [Coalitions of colleges and joint manipulation](coalitions-of-colleges-and-joint-manipulation.md)

## Proof depends on

- [Stable assignments fill equally many seats at each college, including those with quota zero](../../../rural-hospitals-theorem/roster-card-eq-of-stable.md)

Since $|\mu(c)| \le \tilde q_c \le q_c$, each $A_c$ has at most $q_c$ students, and $A_c \succeq_c \mu(c)$ by responsiveness, removing the unacceptable students one at a time. It suffices to show $\varphi(P', q)(c) = A_c$ for each $c \in \bar C$.

Let $\mu'_0$ be $\mu$ with each $c \in \bar C$ keeping only $A_c$ and the other students of $\mu(c)$ unmatched. Call a matching *good* if it is a matching for $(P', q)$, is individually rational, gives each $c \in \bar C$ exactly $A_c$, and every blocking pair consists of an unmatched student and a college outside $\bar C$.

- $\mu'_0$ is good. No pair blocks with a member $c$, since $P'_c$ accepts only the students of $A_c$, all at $c$. A pair $(c', s)$ with $c' \notin \bar C$ and $s$ matched involves the same assignments and preferences as in $\mu$, so it would block $\mu$ for the reported profile, which is stable.
- While a good matching has a blocking pair, pick a blocking student $s$, who is unmatched, and her $P_s$-best college $c'$ among those that block with her. Assign $s$ to $c'$, and if $c'$ was full, unmatch its $P_{c'}$-least student. The argument of [the single-college case](../dropping-strategies-are-exhaustive-for-colleges.md), with all of $\bar C$ in place of its college, shows that the result is good.
- Each step strictly improves one college outside $\bar C$ and leaves the others unchanged, so the steps stop at a good matching $\mu''$ with no blocking pair. It is stable for $(P', q)$ and $\mu''(c) = A_c$ for every $c \in \bar C$.

By the equal-numbers statement, $|\varphi(P', q)(c)| = |\mu''(c)| = |A_c|$, and individual rationality for $P'_c$ gives $\varphi(P', q)(c) \subseteq A_c$. So $\varphi(P', q)(c) = A_c \succeq_c \mu(c)$.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix B.5, Lemma 11 (dropping strategies are exhaustive for coalitional manipulations) and its proof; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
