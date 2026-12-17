# Containment after Boolean projection is language inclusion

Let $\rho_1$ and $\rho_2$ be core spanner representations over the same fixed finite alphabet $\Sigma$, with no requirement that they have the same output variables. For $i\in\{1,2\}$, let $\pi_{\varnothing}\rho_i$ denote projection onto the empty set of output variables. The output relation of $\pi_{\varnothing}\rho_1$ is contained in that of $\pi_{\varnothing}\rho_2$ on every word $w\in\Sigma^*$ if and only if $L(\rho_1)\subseteq L(\rho_2)$.

## Depends on

- [Core spanners](core-spanners.md)
- [Language recognized by a document spanner](spanner-recognized-language.md)

## Proof depends on

None.

## Sources

- Dominik D. Freydenberger and Mario Holldack, "Document Spanners: From Expressive Power to Decision Problems", 19th International Conference on Database Theory (ICDT 2016), LIPIcs 48, article 17, doi:10.4230/LIPIcs.ICDT.2016.17, Section 2.2, Definition 7 and the recognized-language convention, pp. 17:5–17:6, and Definitions 13 and 15, pp. 17:7–17:8.
