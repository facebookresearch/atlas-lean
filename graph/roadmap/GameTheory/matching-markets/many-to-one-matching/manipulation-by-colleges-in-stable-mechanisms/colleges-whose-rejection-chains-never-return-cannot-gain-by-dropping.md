# Colleges whose rejection chains never return cannot gain by dropping

In a [college-admissions market](college-admissions-with-responsive-preferences-and-dropping-strategies.md) with true lists and quotas $(P, q)$, let $\mu$ be the outcome of the [student-optimal stable mechanism](the-student-optimal-stable-mechanism.md) $\varphi$ and $c$ a college. If the [rejection-chains algorithm](the-rejection-chains-algorithm.md) does not return to $c$ for any nonempty input $B^1_c \subseteq \mu(c)$, then no dropping strategy $(P'_c, q_c)$ of $c$ is profitable:

$$\mu(c) \succeq_c \varphi((P'_c, P_{-c}), q)(c).$$

Moreover, under the same hypothesis, for a dropping strategy $(P'_c, q_c)$ with $B^1_c = \{s \in \mu(c) : \varnothing \mathrel{P'_c} s\}$ nonempty, the matching $\mu'$ at the end of the algorithm with input $B^1_c$ has these properties under $(P'_c, P_{-c}, q)$:

1. it is individually rational;
2. no college other than $c$ is part of a blocking pair;
3. if $(s, c)$ [blocks](../../stable-matching-mechanisms-and-incentives/blocks.md) $\mu'$, then $c$ prefers every student of $\mu(c)$ to $s$;
4. if $(s, c)$ blocks $\mu'$ and $\mu'(c) \ne \varnothing$, then $c$ ranks every student of $\mu'(c)$ above $s$ under $P'_c$.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.2, Lemma 2 and Lemma 3 (rejection chains) with their proofs; locators follow the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608> The first claim is the source's Lemma 3 and the four properties are its Lemma 2.
