# Students pre-arranged under the SOSM rank below every assigned student

Let $\varphi$ be the [student-optimal stable mechanism](../the-student-optimal-stable-mechanism.md) and $\mu = \varphi(S, C, P, q)$. If a college $c$ [can manipulate $\varphi$ via pre-arrangement](pre-arranged-matches.md) with a student $s$, then $c$ prefers every student of $\mu(c)$ to $s$:

$$s' \mathrel{P_c} s \quad \text{for every } s' \in \mu(c).$$

So a profitable pre-arrangement is with a student worse than every student $c$ would otherwise receive; the gain must come from better students in the mechanism.

## Depends on

- [Pre-arranged matches](pre-arranged-matches.md)
- [The student-optimal stable mechanism](../the-student-optimal-stable-mechanism.md)

## Proof depends on

- [A profitable pre-arranged student is assigned or ranked below every assigned student](a-profitable-pre-arranged-student-is-assigned-or-ranked-below-every-assigned-student.md)
- [Colleges are worst off at the student-optimal stable matching](../colleges-are-worst-off-at-the-student-optimal-stable-matching.md)

By the previous statement it suffices to rule out $s \in \mu(c)$. Suppose $s \in \mu(c)$, so that $X_{c,s} \succ_c \mu(c)$.

- If $q_c = 1$, then $\mu(c) = \{s\} = X_{c,s}$, which is not a strict gain.
- Let $q_c \ge 2$, and write $q'$ for the quotas with $q'_c = q_c - 1$. Let $\mu'$ be $\mu$ without $s$, with $c$ keeping $B = \mu(c) \setminus \{s\}$. Then $\mu'$ is stable in $(S \setminus \{s\}, C, P_{-s}, q')$: it is individually rational, and a pair that blocked it would block $\mu$, since $c$ has one student fewer and one position fewer.
- Let $A = \varphi(S \setminus \{s\}, C, P_{-s}, q')(c)$, so that $X_{c,s} = A \cup \{s\}$.
- Every $t \in A \setminus B$ prefers $c$ to $\mu'(t)$, since the student-optimal outcome is weakly preferred by every student and lists are strict. As $(t, c)$ does not block $\mu'$, $c$ is full in $\mu'$, with $|B| = q_c - 1$, and prefers each student of $B$ to $t$.
- So, as in [the worst-off statement](../colleges-are-worst-off-at-the-student-optimal-stable-matching.md), $B \cup \{s\}$ is reached from $A \cup \{s\}$ by replacing each student of $A \setminus B$ with a preferred student of $B \setminus A$ and then adding students, each step on a set of at most $q_c$ students. Responsiveness gives $\mu(c) = B \cup \{s\} \succeq_c A \cup \{s\} = X_{c,s}$, a contradiction.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix B.2.1, Lemma 8 and its proof, which uses Theorem 2 of Sönmez (1999); read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
