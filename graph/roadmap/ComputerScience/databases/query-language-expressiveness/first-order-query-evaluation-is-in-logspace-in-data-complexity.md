# First-order query evaluation is in logarithmic space in data complexity

First-order queries here are the relational calculus queries $\varphi(\bar x)$ over a relational database
schema, with equality and without constants, evaluated under the active-domain semantics: quantifiers
range over the constants of the database.

**Theorem.** For every fixed first-order query $q$, the problem $q$-Evaluation (given a database $D$ and a
tuple $\bar a$ of constants of $D$, decide whether $\bar a \in q(D)$) is decided by a deterministic Turing
machine using work space $O(\log n)$ on inputs of length $n$; that is, first-order query evaluation is in
DLOGSPACE in [data complexity](data-expression-and-combined-complexity.md). Since DLOGSPACE is contained in
PTIME, it is also in PTIME in data complexity.

The same holds for every fixed relational algebra query without constants, which defines the same query
as a first-order query without constants.

## Remarks

The source's claims beyond the statement above. Arenas et al. state the theorem for all first-order
queries, constants included, and for tuples of arbitrary constants (Theorem 7.3, p. 56); they prove it for
queries without constants and tuples over the active domain, and leave the general case as an exercise
(Exercise 1.7, p. 87). The source is a preliminary version of a book. Abiteboul, Hull and Vianu prove the
bound for relational calculus queries in their recognition-problem setting (Theorem 17.1.1), where queries
have no constants unless stated otherwise, and note that a query's constants can be supplied as extra
input relations, one for each constant (Section 16.1, p. 421).
A sharper bound places first-order evaluation in $\mathsf{AC}^0$ in data complexity;
see [the data complexity of first-order logic is in AC0](data-complexity-of-first-order-logic-is-in-ac0.md).
Combined complexity is much higher; see
[first-order query evaluation is PSPACE-complete in combined complexity](first-order-query-evaluation-is-pspace-complete.md).

## Depends on

- [Data, expression and combined complexity](data-expression-and-combined-complexity.md)
- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)
- [Relational algebra queries](../relational-algebra/expr.md)
- [Codd's theorem: safe-range calculus equals relational algebra](../relational-calculus/codd-s-theorem-safe-range-calculus-equals-relational-algebra.md)
- [Deterministic logarithmic space](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space.md)
- [Polynomial time on multi-tape machines](../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

None.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definitions 3.3 and 3.6 (pp. 27–30), Theorem 6.1 (p. 49), Theorem 7.3 with its proof (p. 56), Exercise 1.7 (p. 87), and the inclusion DLOGSPACE $\subseteq$ PTIME in Appendix B (p. 612).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition), Section 5.3, Theorem 5.3.10 and Lemma 5.3.11 (p. 80), Section 16.1 (p. 421), Section 16.2 (p. 422), Theorem 17.1.1 (pp. 430–431), and the inclusion logspace $\subseteq$ ptime in Chapter 2 (p. 18). <http://webdam.inria.fr/Alice/pdfs/all.pdf>
