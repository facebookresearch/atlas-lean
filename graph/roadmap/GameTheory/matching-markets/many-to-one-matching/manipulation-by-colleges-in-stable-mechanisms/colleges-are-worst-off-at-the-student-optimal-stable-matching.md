# Colleges are worst off at the student-optimal stable matching

Let $(P, q)$ be lists and quotas of a [college-admissions market](college-admissions-with-responsive-preferences-and-dropping-strategies.md), with responsive preferences $\succ_c$ of the colleges. Let $\mu^*$ be a stable matching that every student weakly prefers to every stable matching: $\mu^*(s) \mathrel{R_s} \nu(s)$ for every stable $\nu$ and every student $s$. Then every stable matching $\nu$ and every college $c$ satisfy

$$\nu(c) \succeq_c \mu^*(c).$$

In particular, the outcome of the [student-optimal stable mechanism](the-student-optimal-stable-mechanism.md) is, for every college, its least preferred stable matching: $\nu(c) \succeq_c \varphi(P, q)(c)$ for every matching $\nu$ stable for $(P, q)$.

The argument below is derived on these pages from the definitions, except one step, that the round procedure gives the matching of resident-proposing deferred acceptance, which rests on its Lean proof; it does not rest on the original sources of this fact.

## Depends on

- [College admissions with responsive preferences and dropping strategies](college-admissions-with-responsive-preferences-and-dropping-strategies.md)
- [The student-optimal stable mechanism](the-student-optimal-stable-mechanism.md)

## Proof depends on

- [Resident DA stable](../../stable-matching-mechanisms-and-incentives/resident-da-stable.md)
- [Resident DA optimal](../../stable-matching-mechanisms-and-incentives/resident-da-optimal.md)

Fix a stable $\nu$ and a college $c$, and write $A = \mu^*(c)$ and $B = \nu(c)$. Both have at most $q_c$ students, all acceptable to $c$, because both matchings are stable.

*Students that $c$ loses.* Let $s \in A \setminus B$. Then $\nu(s) \ne c = \mu^*(s)$, and $s$ weakly prefers $\mu^*(s)$ to $\nu(s)$; her list is strict, so she prefers $c$ to $\nu(s)$. As $s$ is acceptable to $c$ and $(s, c)$ does not block $\nu$, $c$ has $q_c$ students in $\nu$ and prefers each of them to $s$.

*Case $A \subseteq B$.* Add the students of $B \setminus A$ to $A$ one at a time. Each step adds an acceptable student to a set of fewer than $q_c$ students, which responsiveness ranks higher. So $B \succeq_c A$, with equality when $A = B$.

*Case $A \not\subseteq B$.* By the previous step, $|B| = q_c \ge |A|$, and $c$ prefers every student of $B$ to every student of $A \setminus B$. Since

$$|B \setminus A| = |B| - |A \cap B| \ge |A| - |A \cap B| = |A \setminus B|,$$

there are distinct students $b_1, \dots, b_r$ of $B \setminus A$ for the students $a_1, \dots, a_r$ of $A \setminus B$. Replace $a_i$ by $b_i$ for $i = 1, \dots, r$. Each step acts on a set of $|A| \le q_c$ students that contains $a_i$ and not $b_i$, and $c$ prefers $b_i$ to $a_i$, so responsiveness ranks the new set higher. The result is $(A \cap B) \cup \{b_1, \dots, b_r\}$. Then add the other students of $B \setminus A$ one at a time; each is acceptable, and each is added to a set of fewer than $|B| = q_c$ students. This ends at $B$, and $\succ_c$ is a strict linear order, so $B \succ_c A$.

*The student-optimal stable mechanism.* Its market is a Hospitals-Residents market: the students are the residents, the colleges the hospitals, with quotas $q_c \ge 1$, and each agent's acceptable partners are those it ranks above remaining unmatched, in its own order. The two notions of a stable matching coincide. A student who prefers $c$ to her assignment finds $c$ acceptable, because her assignment is acceptable or empty. A college that prefers $s$ to one of its students finds $s$ acceptable, because its students are acceptable. So a blocking pair in either sense is a mutually acceptable pair that blocks in the other. The matching of [resident-proposing deferred acceptance](../../stable-matching-mechanisms-and-incentives/resident-da.md) for these lists and quotas is stable ([Resident DA stable](../../stable-matching-mechanisms-and-incentives/resident-da-stable.md)), and every student weakly prefers it to every other stable matching ([Resident DA optimal](../../stable-matching-mechanisms-and-incentives/resident-da-optimal.md)). The round procedure produces the same matching. Its outcome is stable and student-optimal, and strict preferences imply that two student-optimal stable matchings give each student the same assignment, including the possibility of being unmatched. The Lean theorem `studentOptimalMechanism_eq_residentDA` (under Sources) proves this identification. Taking $\mu^* = \varphi(P, q)$ gives the last claim.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.2, the proof of Lemma 3, which uses this fact and attributes it to Conway in Knuth (1976); read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
- The Lean theorem `studentOptimalMechanism_eq_residentDA`, lines 461–468 of `MathlibExt/GameTheory/Matching/CollegeManipulation/StudentOptimal.lean` at commit `67f2f4431126d3494d4b5dbd40240dbebf47b57b`, for the step that the round procedure gives the matching of resident-proposing deferred acceptance. <https://github.com/facebookresearch/atlas-lean/blob/67f2f4431126d3494d4b5dbd40240dbebf47b57b/MathlibExt/GameTheory/Matching/CollegeManipulation/StudentOptimal.lean#L461-L468>
