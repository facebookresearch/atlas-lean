# Every college has the same number of students at every stable matching

In a [college-admissions market](college-admissions-with-responsive-preferences-and-dropping-strategies.md), any two matchings $\mu, \nu$ that are stable for the same lists and quotas give every college the same number of students: $|\mu(c)| = |\nu(c)|$ for every $c \in C$.

## Depends on

- [College admissions with responsive preferences and dropping strategies](college-admissions-with-responsive-preferences-and-dropping-strategies.md)

## Proof depends on

- [Many-to-one stable matching reduces to one-to-one by quota slots](../../stable-matching-mechanisms-and-incentives/college-admissions-reduces-to-marriage.md)
- [Rural hospitals theorem, marriage case: every stable matching matches the same women](../../rural-hospitals-theorem/rural-hospitals-same-women.md)

In the copies market of the reduction, the students are one side and the copies $c^1, \dots, c^{q_c}$ of the colleges the other; both sides are finite, and every agent strictly ranks the other side together with remaining single. So it is a marriage market with singles. The stable matchings $\mu, \nu$ correspond to stable copies matchings $\mu', \nu'$. By the rural hospitals theorem with the copies in the role of the women, $\mu'$ and $\nu'$ occupy the same copies. By part (i) of the reduction, the occupied copies of $c$ under $\mu'$ are $c^1, \dots, c^{|\mu(c)|}$, and under $\nu'$ they are $c^1, \dots, c^{|\nu(c)|}$. Hence $|\mu(c)| = |\nu(c)|$.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.1, which uses this fact (citing Roth 1984); read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
