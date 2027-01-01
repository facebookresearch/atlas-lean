# Comparing path answers on numbered graphs

Let $G_i=(V_i,E_i)$ for $i=1,2$ be finite directed graphs with edge labels from a finite alphabet $\Sigma$. A regular expression $R$ over $\Sigma$ answers a pair $(x,y)$ in $G_i$ when a directed walk from $x$ to $y$ spells a word of $R$. Write $A_i(R)$ for this relation on $V_i$, viewed as a subset of $(V_1\cup V_2)^2$.

For any bijection $b:V_1\cup V_2\to[n]$, where $[n]=\{0,\ldots,n-1\}$, the answers after applying $b$ to both graphs are $(b\times b)[A_i(R)]$. In particular equality of the two answer sets is preserved and reflected.

Given the numbered graphs and the expression as a finite syntax tree, equality of the answers is decidable. Compute a table for each subexpression on each graph. Use the diagonal on $V_i$ for the empty word, the empty relation for the empty language, and the edge table for a letter. Use union and relational composition for choice and concatenation. For a star with child table $T$, start at the diagonal and repeatedly replace $S$ by $S\cup(S;T)$, where $;$ means first the left relation and then the right one. At most $|V_i|^2$ strict increases occur. Entries outside $V_i^2$ remain false.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [Language denoted by a regular expression](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Prove that after $k$ updates the star table records concatenations of at most $k$ child walks. Treat a walk of length zero at an isolated vertex as a match of the empty word.

## Sources

Derived here. For the determinacy problem see G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, *Can One Escape Red Chains? Regular Path Queries Determinacy is Undecidable*, LICS 2018, Theorem I.1 and the following remark, doi:10.1145/3209108.3209120.
