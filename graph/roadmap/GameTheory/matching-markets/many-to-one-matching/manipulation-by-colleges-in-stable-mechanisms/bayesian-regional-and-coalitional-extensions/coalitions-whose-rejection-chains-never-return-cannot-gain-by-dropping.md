# Coalitions whose rejection chains never return cannot gain by dropping

In a [college-admissions market](../college-admissions-with-responsive-preferences-and-dropping-strategies.md) with true lists and quotas $(P, q)$, let $\mu$ be the outcome of the [student-optimal stable mechanism](../the-student-optimal-stable-mechanism.md) $\varphi$ and $\bar C$ a [coalition](coalitions-of-colleges-and-joint-manipulation.md). Suppose that the [rejection-chains algorithm for coalitions](the-rejection-chains-algorithm-for-coalitions.md) does not return to $\bar C$ for any input $(B^1_c)_{c \in \bar C}$ with $B^1_c \subseteq \mu(c)$ and at least one $B^1_c$ nonempty. Then no dropping strategy $(P'_c, q_c)_{c \in \bar C}$ of the coalition makes any member better off:

$$\mu(c) \succeq_c \varphi((P'_{\bar C}, P_{-\bar C}), q)(c) \quad \text{for every } c \in \bar C.$$

The source proves this through an intermediate statement (its Lemma 12). Under the same hypothesis, for a dropping strategy with $B^1_c = \{s \in \mu(c) : \varnothing \mathrel{P'_c} s\}$ not all empty, the matching $\mu'$ at the end of the algorithm with input $(B^1_c)_{c \in \bar C}$ has the following properties under the dropping report.

1. it is individually rational;
2. no college outside $\bar C$ is part of a blocking pair;
3. if $(s, c)$ blocks $\mu'$ with $c \in \bar C$, then $c$ prefers every student of $\mu(c)$ to $s$;
4. if moreover $\mu'(c) \ne \varnothing$, then $c$ ranks every student of $\mu'(c)$ above $s$ under $P'_c$.

## Depends on

- [The rejection-chains algorithm for coalitions](the-rejection-chains-algorithm-for-coalitions.md)

## Proof depends on

- [Colleges are worst off at the student-optimal stable matching](../colleges-are-worst-off-at-the-student-optimal-stable-matching.md)
- [Colleges whose rejection chains never return cannot gain by dropping](../colleges-whose-rejection-chains-never-return-cannot-gain-by-dropping.md)

The source argues as for a single college.

- Items 1–4 follow from the definitions of the SOSM and of the algorithm. A member rejects only the students it drops, and, since the algorithm never returns, it is offered no one new.
- Starting from $\mu'$, repeatedly let a college in a blocking pair admit its most preferred blocking students up to its quota. Students only improve, no one is newly rejected, and every later blocking pair involves a college with a vacant seat, so this ends at a matching $\mu''$ stable under the dropping report.
- By items 3 and 4, a student newly admitted to a member $c$ is ranked below all of $\mu(c)$ under $P_c$ and below all of $\mu'(c)$ under $P'_c$. Such a student was rejected by $c$ while running the SOSM, so $c$ is full at $\mu$. Responsiveness then gives $\mu(c) \succeq_c \mu''(c)$.
- The SOSM outcome under the dropping report is every college's least preferred stable matching for that report. Since both sets consist of students acceptable under $P'_c$, ranked as under $P_c$, this gives $\mu''(c) \succeq_c \varphi(P', q)(c)$, with $P' = (P'_{\bar C}, P_{-\bar C})$, as in [the single-college case](../colleges-whose-rejection-chains-never-return-cannot-gain-by-dropping.md).

If every $B^1_c$ is empty, $\mu$ itself is stable under the dropping report, and the last step applies with $\mu'' = \mu$.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix B.5.1, Lemma 12 and Lemma 13 (rejection chains with coalitions) with their proofs; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
