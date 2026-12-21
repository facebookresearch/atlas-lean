# Parity of a unary relation is not a constant-free relational-calculus or while query

Let $\mathbf{R} = \{R\}$ be the database schema consisting of a single unary relation symbol $R$, over a countably infinite underlying domain $\mathrm{dom}$ containing $\{1, 2, \dots\}$ with no built-in order. Let $\mathrm{EVEN}$ be the parity sentence over $\mathbf{R}$ that returns $\mathrm{true}$ on a finite instance $I$ over $\mathbf{R}$ if $\lvert I(R)\rvert$ is even and $\mathrm{false}$ otherwise. Under the active-domain measure on $\mathbf{R}$, $\mu_n(\mathrm{EVEN}) = 1$ for every even $n \ge 0$ and $\mu_n(\mathrm{EVEN}) = 0$ for every odd $n \ge 1$, so $\lim_{n \to \infty} \mu_n(\mathrm{EVEN})$ does not exist. Consequently, $\mathrm{EVEN}$ is not expressible by any constant-free query over $\mathbf{R}$ in relational calculus (`CALC`, under active-domain or domain-independent semantics), relational algebra, inflationary fixpoint queries (`while+` or $\mathrm{CALC}+\mu^+$), or `while` queries (`while` or $\mathrm{CALC}+\mu$).

## Depends on

- [Active-domain asymptotic probability and zero-one law](active-domain-asymptotic-probability-and-zero-one-law.md)
- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)
- [Relational algebra queries](../relational-algebra/expr.md)
- [While and inflationary while query languages](while-and-inflationary-while-queries.md)
- [Partial and inflationary fixpoint logic](partial-and-inflationary-fixpoint-logic.md)

## Proof depends on

- [Domain-independent calculus and relational algebra have the same expressive power](../relational-calculus/remaining-clauses-of-codd-s-theorem-safe-range-calculus-rela.md)
- [Active-domain zero-one law for constant-free relational calculus](active-domain-zero-one-law-for-relational-calculus.md)
- [Active-domain zero-one law for constant-free while and fixpoint queries](active-domain-zero-one-law-for-while-queries.md)

## Related topics

- [Zero-one law for first-order logic](../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md): the classical first-order zero-one law for the labelled finite-structure measure on a fixed universe $\{1, \dots, n\}$, which is not the active-domain measure.
- [Even cardinality is not first-order definable](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/even-cardinality-is-not-first-order-definable.md): the Ehrenfeucht–Fraïssé inexpressibility result for parity over the empty signature and over finite linear orders.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition, <http://webdam.inria.fr/Alice/pdfs/all.pdf>): Section 17.3, Definitions 17.3.3-17.3.4 and the parity consequence paragraph, p. 441, Theorems 17.3.7-17.3.8 and the closing paragraph, pp. 444-446, and Exercise 17.19, p. 461; Section 16.3, p. 424 (definition of `even`); see also Proposition 17.3.2, pp. 438-440 (direct hyperplane proof for `while`); Section 5.3, Theorem 5.3.10, p. 80 (the domain-independent calculus, the calculus under active-domain semantics and the relational algebra have the same expressive power); Exercise 5.34(b), p. 103 (even is not a relational algebra query over a unary relation).
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's online copy, dated 7 February 2012, <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>): Section 12.1, pp. 236-237 (the analogous parity consequence under the labelled finite-structure measure).
