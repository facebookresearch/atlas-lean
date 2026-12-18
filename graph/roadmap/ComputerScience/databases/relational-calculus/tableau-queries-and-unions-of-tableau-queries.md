# Tableau queries and unions of tableau queries

Fix a database schema $\mathbf{R}$ together with disjoint countably infinite sets $\mathbf{var}$ of variables and $\mathbf{dom}$ of constants. A tableau $T$ over $\mathbf{R}$ is a finite instance over $\mathbf{R}$ whose tuples are free tuples (entries in $\mathbf{var} \cup \mathbf{dom}$); $T$ may assign the empty set of tuples to some or all relations of $\mathbf{R}$.

A tableau query over $\mathbf{R}$ is a pair $(T, u)$, where $T$ is a tableau over $\mathbf{R}$ and $u$ (the summary tuple) is a free tuple of fixed output arity (in the unnamed perspective) or fixed output sort (in the named perspective) such that every variable occurring in $u$ also occurs in $T$. An embedding of $T$ into a finite instance $I$ over $\mathbf{R}$ is a valuation $\nu : \mathrm{var}(T) \to \mathbf{dom}$ (extended as the identity on $\mathbf{dom}$) such that $\nu(T) \subseteq I$, meaning $\nu(v) \in I(R)$ for every $R \in \mathbf{R}$ and every free tuple $v \in T(R)$. The answer of $(T, u)$ on $I$ is

$$(T, u)(I) = \{\nu(u) \mid \nu \text{ is an embedding of } T \text{ into } I\}.$$

A tableau query with equality over $\mathbf{R}$ adjoins a finite set $E$ of equality atoms $e = e'$ ($e, e' \in \mathbf{var} \cup \mathbf{dom}$) to a tableau query $(T, u)$ (retaining the summary condition that every variable occurring in $u$ occurs in $T$), subject to range restriction: every variable occurring in $T$ or $E$ is related, under the reflexive, symmetric and transitive closure of $E$, to a constant or to a variable occurring in $T$. Its answer on a finite instance $I$ over $\mathbf{R}$ is the set of tuples $\nu(u)$ over all valuations $\nu : \mathrm{var}(T) \cup \mathrm{var}(E) \to \mathbf{dom}$ (extended as the identity on $\mathbf{dom}$) such that $\nu(T) \subseteq I$ and $\nu(e) = \nu(e')$ for every $(e = e') \in E$.

A union of tableau queries over $\mathbf{R}$ is a pair $(\{T_1, \dots, T_n\}, u)$ where $n \ge 1$, $u$ is a single shared summary tuple, and $(T_i, u)$ is a tableau query over $\mathbf{R}$ for every $i \in \{1, \dots, n\}$. Its answer on a finite instance $I$ over $\mathbf{R}$ is

$$(\{T_1, \dots, T_n\}, u)(I) = \bigcup_{i=1}^n (T_i, u)(I).$$

Equality is incorporated into a union of tableau queries by allowing each component tableau query $(T_i, u)$ to carry a finite set $E_i$ of equality atoms as above (with every variable of $u$ still occurring in every $T_i$).

## Depends on

- [Answers of a conjunctive query](../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Tableau query](../dependencies-and-the-chase/tableau-query.md)
- [Named and positional relational carriers](named-positional-relational-carrier-bridge.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.2 Definition 4.2.3 (p. 43) and equality extension (p. 48), and Section 4.5 (p. 63).
