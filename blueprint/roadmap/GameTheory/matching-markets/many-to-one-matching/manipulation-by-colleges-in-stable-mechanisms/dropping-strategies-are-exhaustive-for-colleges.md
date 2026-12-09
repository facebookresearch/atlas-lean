# Dropping strategies are exhaustive for colleges

Let $\varphi$ be a stable mechanism for [college-admissions markets](college-admissions-with-responsive-preferences-and-dropping-strategies.md), $(P, q)$ the true lists and quotas, and $\mu = \varphi((\tilde P_c, P_{-c}), (\tilde q_c, q_{-c}))$ the outcome of some report of college $c$. Let $P'_c$ list the students of $A = \{s \in \mu(c) : s \mathrel{P_c} \varnothing\}$ in their order under $P_c$ and declare every other student unacceptable. Then $(P'_c, q_c)$ is a dropping strategy and

$$\varphi((P'_c, P_{-c}), q)(c) \succeq_c \mu(c).$$

So whatever a college gains by some report, it gains at least as much by a dropping strategy.

## Depends on

- [College admissions with responsive preferences and dropping strategies](college-admissions-with-responsive-preferences-and-dropping-strategies.md)

## Proof depends on

- [Stable assignments fill equally many seats at each college, including those with quota zero](../../rural-hospitals-theorem/roster-card-eq-of-stable.md)

Write $P' = (P'_c, P_{-c})$. Every set of at most $q_c$ students acceptable under $P_c$ is ranked at least as high as $\varnothing$, by adding its students to $\varnothing$ one at a time. Also, removing an unacceptable student from a set of at most $q_c$ students moves it up. So if $|\mu(c)| > q_c$, then $\mu(c) \prec_c \varnothing \preceq_c \varphi(P', q)(c)$, since the latter has at most $q_c$ students acceptable under $P'_c$ and hence under $P_c$. If $|\mu(c)| \le q_c$, then $A \succeq_c \mu(c)$ by removing the unacceptable students of $\mu(c)$ one at a time. It therefore suffices to show that $\varphi(P', q)(c) = A$ when $|A| \le q_c$, which holds whenever $|\mu(c)| \le q_c$.

*A stable matching that gives $c$ exactly $A$.* Let $\mu'_0$ be $\mu$ with $c$ keeping only $A$ and the other students of $\mu(c)$ unmatched. Call a matching *good* if it is a matching for $(P', q)$, satisfies individual rationality, gives $c$ exactly $A$, and every blocking pair consists of an unmatched student and a college other than $c$.

- $\mu'_0$ is good. Its quotas hold and individual rationality holds because they hold for $\mu$. No pair blocks with $c$, because $P'_c$ finds acceptable only the students of $A$, all at $c$. A pair $(c', s)$ with $c' \ne c$ and $s$ matched in $\mu'_0$ involves the same assignments and preferences as in $\mu$, so it would block $\mu$ for the reported profile, which is stable.
- If a good $\mu'_k$ has a blocking pair, pick a blocking student $s$, who is unmatched, and her $P_s$-best college $c'$ among those that block with her. Let $\mu'_{k+1}$ assign $s$ to $c'$, and if $c'$ was full, unmatch its $P_{c'}$-least student $t$; then $t \ne s$, since $c'$ prefers $s$ to one of its students. Quotas and individual rationality still hold, and $c$ still has $A$. A pair $(e, s)$ blocking $\mu'_{k+1}$ has $e \ne c'$ and $e \ne c$ with $e$'s students unchanged, so $(e, s)$ blocked $\mu'_k$ with $e$ preferred to $c'$, contradicting the choice of $c'$. A pair $(e, s'')$ with another matched student $s''$, whose assignment is unchanged, blocks $\mu'_k$ too. If $e \ne c'$, $e$'s students are unchanged. If $e = c'$ and $c'$ had room in $\mu'_k$, then $s''$ is acceptable to $c'$. If $c'$ was full and $c'$ prefers $s''$ to some student $x$ of $\mu'_{k+1}(c')$, then $s'' \mathrel{P_{c'}} x \mathrel{P_{c'}} t$ or $x = s$ and $s'' \mathrel{P_{c'}} s \mathrel{P_{c'}} t$, with $t \in \mu'_k(c')$. Either case contradicts that $\mu'_k$ is good. So $\mu'_{k+1}$ is good.
- Each step strictly improves $c'$ under $\succ_{c'}$ by responsiveness and leaves the other colleges unchanged. As there are finitely many sets of students, the steps stop at a good matching $\mu''$ with no blocking pair, which is stable for $(P', q)$ with $\mu''(c) = A$.

*Conclusion.* By the equal-numbers statement, $|\varphi(P', q)(c)| = |\mu''(c)| = |A|$. Individual rationality for $P'_c$ gives $\varphi(P', q)(c) \subseteq A$, so $\varphi(P', q)(c) = A \succeq_c \mu(c)$.

The case in which $\mu(c)$ has more students than the true quota is treated separately at the start.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Lemma 1 (Section I.B) and its proof in Appendix B.1.1; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
