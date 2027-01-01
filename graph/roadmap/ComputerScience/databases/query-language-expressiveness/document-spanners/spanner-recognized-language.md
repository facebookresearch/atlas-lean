# Language recognized by a document spanner

Let $P$ be a document spanner over a fixed finite alphabet $\Sigma$, and let $P(w)$ be its output relation on the finite word $w$. The language recognized by $P$ is $L(P)=\{w\in\Sigma^* : P(w)\ne\varnothing\}$, where $\Sigma^*$ includes the empty word. If $P$ is Boolean, meaning that its set of output variables is empty, a word belongs to $L(P)$ exactly when $P(w)$ contains the unique empty tuple. For a spanner representation $\rho$, write $L(\rho)$ for the language recognized by the document spanner it denotes.

## Depends on

- [Core spanners](core-spanners.md)

## Proof depends on

None.

## Sources

- Dominik D. Freydenberger and Mario Holldack, "Document Spanners: From Expressive Power to Decision Problems", 19th International Conference on Database Theory (ICDT 2016), LIPIcs 48, article 17, doi:10.4230/LIPIcs.ICDT.2016.17, Section 2.2, p. 17:6 (recognized languages) and p. 17:8 (notation following Definition 15).
