# Pre-arranged matches

In a [college-admissions market](../college-admissions-with-responsive-preferences-and-dropping-strategies.md) $(S, C, P, q)$ with a [stable mechanism](../college-admissions-with-responsive-preferences-and-dropping-strategies.md) $\varphi$, a college $c$ and a student $s$ may *pre-arrange* a match before the mechanism runs. Then $s$ leaves the market, and $c$ takes part with one position fewer:

$$X_{c,s} = \varphi(S \setminus \{s\}, C, P_{-s}, (q_c - 1, q_{-c}))(c) \cup \{s\}.$$

When $q_c = 1$, $c$ takes no further students, and $X_{c,s} = \{s\}$. The pair $(c, s)$ *manipulates $\varphi$ via pre-arrangement* if both weakly gain and at least one strictly gains:

$$X_{c,s} \succeq_c \varphi(S, C, P, q)(c) \quad \text{and} \quad c \mathrel{R_s} \varphi(S, C, P, q)(s).$$

Here $R_s$ is the weak form of $P_s$. College $c$ *can manipulate via pre-arrangement* if the first relation is strict for some student $s$ who satisfies the second.

## Depends on

- [College admissions with responsive preferences and dropping strategies](../college-admissions-with-responsive-preferences-and-dropping-strategies.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Tayfun Sönmez, "Can pre-arranged matches be avoided in two-sided matching markets?", Journal of Economic Theory 86 (1999), 148–156, Section 3, the definition of manipulation via pre-arranged matches, which allows a hospital with capacity 0; read in the author-hosted copy of the published article.
- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix A.1, manipulation via pre-arranged matches, in which the college gains strictly; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
