# Decomposition into regex path languages

Given any variable-star-free extended regular expression $\alpha$, one can compute a finite list of regex paths $\alpha_1,\ldots,\alpha_n$ over the same alphabet, with $n\ge 1$, such that $L(\alpha)=\bigcup_{i=1}^{n}L(\alpha_i)$.

## Depends on

- [Language of an extended regular expression](extended-regular-expression-language.md)
- [Variable-star-free extended regular expressions](variable-star-free-regex.md)
- [Regex paths](regex-path.md)

## Proof depends on

None.

## Sources

- Dominik D. Freydenberger and Mario Holldack, "Document Spanners: From Expressive Power to Decision Problems", 19th International Conference on Database Theory (ICDT 2016), doi:10.4230/LIPIcs.ICDT.2016.17, Section 3.3, Lemma 32 and the preceding distribution argument, p. 17:11.
