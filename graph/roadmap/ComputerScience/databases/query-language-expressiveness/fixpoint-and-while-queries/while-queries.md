# The while queries: while, partial fixpoint logic and noninflationary Datalog are equivalent

On inputs with nonempty active domain, the languages $\mathrm{while}$, $\mathrm{CALC}{+}\mu$ and $\mathrm{datalog}^{\neg\neg}$, under their noninflationary semantics, are equivalent: every query expressible in one of them is expressible in each of the others. In particular, the while queries are the queries expressible in any of them.

## Depends on

- [While and inflationary while query languages](../while-and-inflationary-while-queries.md)
- [Partial and inflationary fixpoint logic](../partial-and-inflationary-fixpoint-logic.md)
- [Inflationary and noninflationary Datalog with negation](inflationary-and-noninflationary-datalog-with-negation.md)

## Proof depends on

- [Equivalence of while+ with CALC+μ+ and while with CALC+μ](../equivalence-of-while-and-fixpoint-logics.md), for the two languages without Datalog

## Expansion

- The source proves the theorem by the noninflationary analogues of Lemmas 14.4.1 and 14.4.4, the equivalence of $\mathrm{CALC}{+}\mu$ and $\mathrm{datalog}^{\neg\neg}$ being left as Exercise 14.21 (p. 367); it uses Lemma 14.2.5 (p. 352) and the noninflationary case of Lemma 14.3.4 (p. 359).

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 14.4.6 and the paragraphs before and after it, p. 367.
