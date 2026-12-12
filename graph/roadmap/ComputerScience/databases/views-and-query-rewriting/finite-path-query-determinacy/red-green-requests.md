# Red and green copies of a path query

Let $\Sigma_G$ and $\Sigma_R$ be disjoint copies of the edge alphabet $\Sigma$. Write $G(L)$ and $R(L)$ for a language $L$ with every letter recolored green or red. On graphs over the combined alphabet, a regular constraint $X\to Y$ requires that every ordered pair joined by an $X$-path is also joined by a $Y$-path. A request in a graph $D$ is a triple $(u,v,X\to Y)$ for which $(u,v)\in X(D)\setminus Y(D)$.

For a family $\mathcal Q$ of path languages, $\mathcal Q^{\leftrightarrow}$ contains both $G(L)\to R(L)$ and $R(L)\to G(L)$ for each $L\in\mathcal Q$. To answer a request, choose a word $w\in Y$ and add a path labeled $w$ from $u$ to $v$, with fresh internal vertices, keeping all of $D$.

## Depends on

- [Regular path queries and finite path languages](path-queries.md)

## Proof depends on

None.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, §4.1 and Algorithm 1, p. 15:6.
