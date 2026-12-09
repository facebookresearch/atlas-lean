# Rational length series of unambiguous regexes

This page concerns regular expressions over a finite alphabet in which every union, concatenation and star is unambiguous. It asks what kind of formal power series counts the words of each length in the language such an expression denotes.

For a language $L$ over a finite alphabet $\Sigma$, $\operatorname{countAtLength}(L,n)$ is the number of words of length $n$ in $L$. The length series of $L$ is the formal power series $L(z)=\sum_{n\ge0}\operatorname{countAtLength}(L,n)z^n$.

A regular expression over $\Sigma$ is built from $\emptyset$, the empty word and the letters of $\Sigma$ by union $r+s$, concatenation $rs$ and star $r^*$. It denotes a language over $\Sigma$. The expression is unambiguous when every subexpression meets three conditions:

- every union $r+s$ combines disjoint languages;
- every concatenation $rs$ gives each word of its language one decomposition into a word of the language of $r$ followed by a word of the language of $s$;
- every star $r^*$ has the language $L$ of $r$ exclude the empty word, and every word of $L^*$ has a unique ordered factorisation into words of $L$, with zero factors allowed.

The rules translate these operations into length series:

- a disjoint union gives the sum of the length series;
- an unambiguous concatenation $LM$ gives the product $L(z)M(z)$;
- an unambiguous star $L^*$ gives the formal inverse $(1-L(z))^{-1}$.

A formal power series is rational when it equals $P(z)/Q(z)$ for polynomials $P$ and $Q$ with $Q(0)\ne0$.

**Theorem.** Applying the rules throughout an unambiguous regular expression gives a rational length series. In particular, the language denoted by an unambiguous regular expression over $\Sigma$ has a rational length series.

## Depends on

- [Count At Length](../../../../../TheoryOfComputation/undecidable-problems/extended-finite-automata/count-at-length.md)
- [Language denoted by a regular expression](../../../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

- [Length series of a disjoint union](length-series-of-a-disjoint-union.md)
- [Length series of an unambiguous concatenation](length-series-of-an-unambiguous-concatenation.md)
- [Length series of an unambiguous star](length-series-of-an-unambiguous-star.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.3.1, printed p. 301; Appendix A.7, regular expression multiplicity and unambiguity, printed pp. 733–735](https://ac.cs.princeton.edu/home/AC.pdf).
