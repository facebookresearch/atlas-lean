# Length series of unambiguous language operations

For a language $L$ over a finite alphabet, use $L(z)=\sum_{n\ge0}\operatorname{countAtLength}(L,n)z^n$. Disjoint union gives the sum of the length series. If each word of $LM$ has one decomposition into an $L$ word and an $M$ word, the length series of $LM$ is $L(z)M(z)$.

If $L$ excludes the empty word and every word in $L^*$ has a unique ordered factorisation into words of $L$, with zero factors allowed, the length series of $L^*$ is the formal inverse $(1-L(z))^{-1}$. Applying the rules throughout an unambiguous regular expression gives a rational length series.

## Depends on

- [Count At Length](../../../../../TheoryOfComputation/undecidable-problems/extended-finite-automata/count-at-length.md)
- [Language denoted by a regular expression](../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.3.1, (11)–(12), printed p. 301; Appendix A.7, regular expression multiplicity and unambiguity, printed pp. 733–735](https://ac.cs.princeton.edu/home/AC.pdf).
