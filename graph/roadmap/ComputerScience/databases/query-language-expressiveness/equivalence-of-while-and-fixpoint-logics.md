# Equivalence of while+ with CALC+μ+ and while with CALC+μ

Over any finite database schema $\mathbf{R}$ under active-domain semantics, with the languages as defined (constants allowed):

1. The query languages `while+` and $\mathrm{CALC}+\mu^+$ have the same expressive power (defining the class of *fixpoint queries*), and every query in this class is total on finite instances.
2. The query languages `while` and $\mathrm{CALC}+\mu$ have the same expressive power (defining the class of *while queries*), and every fixpoint query is a while query.

## Depends on

- [While and inflationary while query languages](while-and-inflationary-while-queries.md)
- [Partial and inflationary fixpoint logic](partial-and-inflationary-fixpoint-logic.md)

## Proof depends on

- [Domain-independent calculus and relational algebra have the same expressive power](../relational-calculus/remaining-clauses-of-codd-s-theorem-safe-range-calculus-rela.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition, <http://webdam.inria.fr/Alice/pdfs/all.pdf>): Section 14.4, Lemma 14.4.1, pp. 360-361, Theorems 14.4.5-14.4.6, p. 367, and Figure 14.2, p. 368; Section 14.2, p. 353 (fixpoint queries are always defined); Chapter 17 introduction, p. 429, and Section 17.3, p. 444 (every fixpoint query is a while query).
