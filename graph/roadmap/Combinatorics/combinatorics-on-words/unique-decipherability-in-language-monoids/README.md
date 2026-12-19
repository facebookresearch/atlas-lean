# Unique decipherability in language monoids

Whether a finite set of languages freely generates the submonoid it generates under concatenation is the code problem lifted from words to languages.

The undecidability proof starts with the [pairs-of-words freeness theorem](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/freeness-of-3-3-natural-matrices-with-13.md). It uses the clause for the trace monoid formed by the direct product of two binary free monoids, not the clause about matrices. The construction first represents those pairs by regular languages over four letters. A fixed-length binary encoding then reduces the alphabet to two letters.

- [A product-preserving injection from pairs of words to regular languages](pairs-of-words-to-regular-languages.md)
- [Unique decipherability of regular languages is undecidable over a binary alphabet](binary-regular-language-decipherability.md)

For finite sets of words, viewed as sets of singleton languages, the classical Sardinas–Patterson algorithm decides the problem. The unary cases for finite and regular languages are also decidable. The reduction below uses languages with an infinite mixed-word part and does not address the non-unary problem for finite sets of finite languages, which Karhumäki and Saarela leave open.

## Sources

- Juhani Karhumäki and Aleksi Saarela, "The unique decipherability in the monoid of regular languages is undecidable", *Fundamenta Informaticae* 110(1–4):197–200, 2011, doi:[10.3233/FI-2011-537](https://doi.org/10.3233/FI-2011-537); [author copy](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), pp. 1–2, introduction, and p. 3, concluding remark on finite languages.
