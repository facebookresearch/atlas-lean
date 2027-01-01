# College admissions with responsive preferences and dropping strategies

A *college-admissions market* has finite disjoint sets $S$ of students and $C$ of colleges. Each student $s$ has a strict preference list $P_s$ over $C \cup \{\varnothing\}$, where $\varnothing$ is remaining unmatched. Each college $c$ has a quota $q_c \ge 1$, a strict preference list $P_c$ over $S \cup \{\varnothing\}$ ($s$ is *acceptable* to $c$ if $s \mathrel{P_c} \varnothing$), and a strict linear order $\succ_c$ on the subsets of $S$ that is *responsive* to $(P_c, q_c)$:

- every set with more than $q_c$ students is ranked below $\varnothing$;
- for $A$ with $|A| < q_c$ and $s \notin A$, $A \cup \{s\} \succ_c A$ exactly when $s \mathrel{P_c} \varnothing$;
- for $A$ with $|A| \le q_c$, $t \in A$ and $s \notin A$, $(A \setminus \{t\}) \cup \{s\} \succ_c A$ exactly when $s \mathrel{P_c} t$.

A *matching* $\mu$ assigns each student to at most one college and each college $c$ at most $q_c$ students. It is *stable* for the lists and quotas $(P, q)$ in the sense of [many-to-one stable matching](../../stable-matching-mechanisms-and-incentives/college-admissions-reduces-to-marriage.md): every student finds her college acceptable, every college finds each of its students acceptable, and no student $s$ and college $c$ are such that $s$ prefers $c$ to her assignment and $c$ either has fewer than $q_c$ students and finds $s$ acceptable, or prefers $s$ to one of its students.

A *stable mechanism* $\varphi$ maps every reported profile of lists and quotas $(P, q)$ to a matching $\varphi(P, q)$ that is stable for $(P, q)$. A college $c$ may report any list $\tilde P_c$ and any nonnegative integer quota $\tilde q_c$, including zero; it gains from the report if

$$\varphi((\tilde P_c, P_{-c}), (\tilde q_c, q_{-c}))(c) \succ_c \varphi(P, q)(c).$$

A *dropping strategy* of $c$ keeps the true quota $q_c$, so only the reported list $P'_c$ varies. The report $(P'_c, q_c)$ is a dropping strategy exactly when:

- every student acceptable under $P'_c$ is acceptable under $P_c$;
- for any two students $s,t$ acceptable under $P'_c$, $s \mathrel{P'_c} t$ if and only if $s \mathrel{P_c} t$.

The college may keep all or none of its acceptable students. The order below the empty seat is unrestricted. This test on lists also makes sense for arbitrary sets $S$ and $C$, with decidable equality on $S$ and the responsive orders above taken on finite subsets of $S$.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Section I.A and the definition of dropping strategies in Appendix B.1; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
- Kojima and Pathak cite A. E. Roth, "The college admissions problem is not equivalent to the marriage problem", Journal of Economic Theory 36 (1985), 277–288, for the formal definition of responsiveness; the three conditions above spell out that condition.
