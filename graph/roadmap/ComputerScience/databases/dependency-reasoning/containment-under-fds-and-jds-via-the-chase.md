# Containment of tableau queries under functional and join dependencies via the chase

For tableau queries $(T_1, t_1)$ and $(T_2, t_2)$ without constants over a relation schema $R$, with the same summary
positions, and a set $F$ of functional dependencies and join dependencies over $R$, write $(T_1, t_1) \subseteq_F (T_2, t_2)$
when $(T_1, t_1)(I) \subseteq (T_2, t_2)(I)$ for every instance $I$ of $R$, over any domain of values, that satisfies $F$,
and $\equiv_F$ for containment both ways. Then $(T_1, t_1) \subseteq_F (T_2, t_2)$ if and only if
$\mathrm{chase}(T_1, t_1, F) \subseteq \mathrm{chase}(T_2, t_2, F)$ (containment on all instances), and
$(T_1, t_1) \equiv_F (T_2, t_2)$ if and only if the two chases are equivalent, where the chase is the result of
[chasing the tableau query by $F$](../dependencies-and-the-chase/chasing-tableau-queries-with-functional-and-join-dependencie.md).

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, the restriction to tableau queries with no constants at the start of Section 8.4 (p. 175) and Theorem 8.4.8 (p. 177).
