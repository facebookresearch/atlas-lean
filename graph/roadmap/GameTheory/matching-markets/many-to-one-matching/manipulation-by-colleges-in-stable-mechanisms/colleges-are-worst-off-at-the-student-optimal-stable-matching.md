# Colleges are worst off at the student-optimal stable matching

Let $(P, q)$ be lists and quotas of a [college-admissions market](college-admissions-with-responsive-preferences-and-dropping-strategies.md), with responsive preferences $\succ_c$ of the colleges. Let $\mu^*$ be a [stable](../../stable-matching-mechanisms-and-incentives/is-stable.md) matching that every student weakly prefers to every stable matching: $\mu^*(s) \mathrel{R_s} \nu(s)$ for every stable $\nu$ and every student $s$. Then every stable matching $\nu$ and every college $c$ satisfy

$$\nu(c) \succeq_c \mu^*(c).$$

In particular, the outcome of the [student-optimal stable mechanism](the-student-optimal-stable-mechanism.md) is, for every college, its least preferred stable matching: $\nu(c) \succeq_c \varphi(P, q)(c)$ for every matching $\nu$ stable for $(P, q)$.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.2, the proof of Lemma 3, which uses this fact and attributes it to Conway in Knuth (1976); locators follow the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608> The statement is derived here from the definitions.
