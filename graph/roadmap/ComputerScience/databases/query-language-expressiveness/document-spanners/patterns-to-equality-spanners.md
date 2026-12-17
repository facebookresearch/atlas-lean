# Erasing pattern languages admit polynomial-time spanner encodings

Fix a finite terminal alphabet $\Sigma$ with at least two letters and an infinite variable alphabet $X$ disjoint from $\Sigma$. Given a nonempty pattern $\alpha\in(\Sigma\cup X)^+$, one can construct in time polynomial in its encoded length a representation $\rho_\alpha\in\mathrm{RGX}^{\{\zeta^{=}\}}$ such that $L(\rho_\alpha)=L(\alpha)$. Here $L(\alpha)$ is the erasing language: each variable is replaced consistently by a word of $\Sigma^*$, possibly empty, and terminals are unchanged. The construction keeps terminal letters literal and replaces each variable occurrence by its own fresh span capture matching an arbitrary word in $\Sigma^*$. It then applies string-equality selection to the captures of each variable that occurs at least twice. Thus the representation uses exactly one distinct span variable per variable occurrence of $\alpha$.

## Depends on

- [Core spanners](core-spanners.md)
- [Language recognized by a document spanner](spanner-recognized-language.md)
- [Pattern](../../../../TheoryOfComputation/undecidable-problems/words-morphisms-and-patterns/inclusion-and-equivalence-of-pattern-languages/pattern.md)
- [Erasing Language](../../../../TheoryOfComputation/undecidable-problems/words-morphisms-and-patterns/inclusion-and-equivalence-of-pattern-languages/erasing-language.md)

## Proof depends on

None.

## Sources

- Dominik D. Freydenberger and Mario Holldack, "Document Spanners: From Expressive Power to Decision Problems", 19th International Conference on Database Theory (ICDT 2016), LIPIcs 48, article 17, doi:10.4230/LIPIcs.ICDT.2016.17, Section 3.1, Definition 16, Theorem 18, and Example 19, p. 17:8; Section 4.1, p. 17:13 (occurrence count).
