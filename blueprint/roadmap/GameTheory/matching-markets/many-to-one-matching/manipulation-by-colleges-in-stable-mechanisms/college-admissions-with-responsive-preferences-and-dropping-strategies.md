# College admissions with responsive preferences and dropping strategies

A *college-admissions market* has finite disjoint sets $S$ of students and $C$ of colleges. Each student $s$ has a strict preference list $P_s$ over $C \cup \{\varnothing\}$, where $\varnothing$ is remaining unmatched. Each college $c$ has a quota $q_c \ge 1$, a strict preference list $P_c$ over $S \cup \{\varnothing\}$ ($s$ is *acceptable* to $c$ if $s \mathrel{P_c} \varnothing$), and a strict linear order $\succ_c$ on the subsets of $S$ that is *responsive* to $(P_c, q_c)$:

- every set with more than $q_c$ students is ranked below $\varnothing$;
- for $A$ with $|A| < q_c$ and $s \notin A$, $A \cup \{s\} \succ_c A$ exactly when $s \mathrel{P_c} \varnothing$;
- for $A$ with $|A| \le q_c$, $t \in A$ and $s \notin A$, $(A \setminus \{t\}) \cup \{s\} \succ_c A$ exactly when $s \mathrel{P_c} t$.

A *matching* $\mu$ assigns each student to at most one college and each college $c$ at most $q_c$ students. It is *stable* for the lists and quotas $(P, q)$ in the sense of [many-to-one stable matching](../../stable-matching-mechanisms-and-incentives/college-admissions-reduces-to-marriage.md): every student finds her college acceptable, every college finds each of its students acceptable, and no student $s$ and college $c$ are such that $s$ prefers $c$ to her assignment while $c$ has fewer than $q_c$ students and finds $s$ acceptable, or prefers $s$ to one of its students.

A *stable mechanism* $\varphi$ maps every reported profile of lists and quotas $(P, q)$ to a matching $\varphi(P, q)$ that is stable for $(P, q)$. A college $c$ may report any list and quota $(\tilde P_c, \tilde q_c)$; it gains from the report if

$$\varphi((\tilde P_c, P_{-c}), (\tilde q_c, q_{-c}))(c) \succ_c \varphi(P, q)(c).$$

A *dropping strategy* of $c$ is a report $(P'_c, q_c)$ with the true quota in which every student acceptable under $P'_c$ is acceptable under $P_c$ and the acceptable students keep their relative order under $P_c$: it only declares some acceptable students unacceptable.

## Depends on

- [Many-to-one stable matching reduces to one-to-one by quota slots](../../stable-matching-mechanisms-and-incentives/college-admissions-reduces-to-marriage.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Section I.A and the definition of dropping strategies in Appendix B.1; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
- Kojima and Pathak cite A. E. Roth, "The college admissions problem is not equivalent to the marriage problem", Journal of Economic Theory 36 (1985), 277–288, for the formal definition of responsiveness; the three conditions above spell out that standard condition.
