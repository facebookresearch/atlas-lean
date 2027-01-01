# The fixpoint queries: inflationary while, fixpoint logic and Datalog with negation are equivalent

The languages $\mathrm{while}^+$, $\mathrm{CALC}{+}\mu^+$ and $\mathrm{datalog}^\neg$ under the inflationary semantics are equivalent: every query expressible in one of them is expressible in each of the others. In particular, the fixpoint queries are the queries expressible in any of them.

## Depends on

- [While and inflationary while query languages](../while-and-inflationary-while-queries.md)
- [Partial and inflationary fixpoint logic](../partial-and-inflationary-fixpoint-logic.md)
- [Inflationary and noninflationary Datalog with negation](inflationary-and-noninflationary-datalog-with-negation.md)

## Proof depends on

- [Equivalence of while+ with CALC+μ+ and while with CALC+μ](../equivalence-of-while-and-fixpoint-logics.md), for the two languages without Datalog

## Expansion

- The source proves the theorem from Lemma 14.4.1, that $\mathrm{CALC}{+}\mu^+$ and $\mathrm{while}^+$ are equivalent (p. 360), and Lemma 14.4.4, that $\mathrm{CALC}{+}\mu^+$ and $\mathrm{datalog}^\neg$ are equivalent (p. 363). These use Lemma 14.2.5, that simultaneous induction reduces to a single fixpoint operator (p. 352), and Lemma 14.3.4, that every $\mathrm{datalog}^\neg$ query is a $\mathrm{CALC}{+}\mu^+$ query with a single fixpoint operator applied to an existential formula (p. 359).

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 14.4.5 and the paragraph after it, p. 367; Section 14.2, p. 353 (terminology for inflationary queries).
