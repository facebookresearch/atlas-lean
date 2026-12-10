# Colleges whose rejection chains never return cannot gain by dropping

In a [college-admissions market](college-admissions-with-responsive-preferences-and-dropping-strategies.md) with true lists and quotas $(P, q)$, let $\mu$ be the outcome of the [student-optimal stable mechanism](the-student-optimal-stable-mechanism.md) $\varphi$ and $c$ a college. If the [rejection-chains algorithm](the-rejection-chains-algorithm.md) does not return to $c$ for any nonempty input $B^1_c \subseteq \mu(c)$, then no dropping strategy $(P'_c, q_c)$ of $c$ is profitable:

$$\mu(c) \succeq_c \varphi((P'_c, P_{-c}), q)(c).$$

The source proves this through an intermediate statement (its Lemma 2). Under the same hypothesis, for a dropping strategy $(P'_c, q_c)$ with $B^1_c = \{s \in \mu(c) : \varnothing \mathrel{P'_c} s\}$ nonempty, the matching $\mu'$ at the end of the algorithm with input $B^1_c$ has these properties under $(P'_c, P_{-c}, q)$:

1. it is individually rational;
2. no college other than $c$ is part of a blocking pair;
3. if $(s, c)$ blocks $\mu'$, then $c$ prefers every student of $\mu(c)$ to $s$;
4. if $(s, c)$ blocks $\mu'$ and $\mu'(c) \ne \varnothing$, then $c$ ranks every student of $\mu'(c)$ above $s$ under $P'_c$.

## Depends on

- [The rejection-chains algorithm](the-rejection-chains-algorithm.md)

## Proof depends on

- [College admissions with responsive preferences and dropping strategies](college-admissions-with-responsive-preferences-and-dropping-strategies.md)
- [Colleges are worst off at the student-optimal stable matching](colleges-are-worst-off-at-the-student-optimal-stable-matching.md)

The proof in the source first establishes items 1–4 from the definitions of the SOSM and of the algorithm. It then lets $c$ admit, to $\mu'$, its $P'_c$-best students among those who prefer $c$ to their assignment, up to its quota, giving a matching $\mu''$. By item 3 and responsiveness, $\mu(c) \succeq_c \mu''(c)$. Next, while some college with a vacant seat is in a blocking pair, that college admits its best blocking student. This ends at a matching $\mu'''$ that is stable under the dropping report, with $\mu''(c)$ weakly preferred to $\mu'''(c)$ under $P'_c$, because students only improve. Finally, the outcome of the SOSM is every college's least preferred stable matching. So $\mu'''(c)$ is weakly preferred to $\varphi((P'_c, P_{-c}), q)(c)$ under $P'_c$, and hence under $P_c$ for the dropping strategy.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.2, Lemma 2 and Lemma 3 (rejection chains) with their proofs; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
