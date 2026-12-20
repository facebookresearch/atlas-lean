# Active-domain zero-one law for constant-free while and fixpoint queries

Let $\mathbf{R}$ be a finite nonempty database schema in which every relation symbol has arity at least $1$. Over all finite instances of $\mathbf{R}$ (with no built-in order), both of the following classes of constant-free sentences have an active-domain zero-one law (for every sentence $q$ in either class, $\lim_{n \to \infty} \mu_n(q)$ exists and equals either $0$ or $1$):

1. Total constant-free Boolean $\mathrm{CALC}+\mu$ queries, and in particular constant-free Boolean $\mathrm{CALC}+\mu^+$ queries.
2. Total constant-free Boolean `while` queries (with or without the $0$-ary Boolean constant $\{\langle\rangle\}$), and in particular constant-free Boolean `while+` queries.

The same holds for both classes on the class $\mathcal{C}$ of finite loopless directed graphs over a single binary relation symbol $G$, where $S_{\mathcal{C}} = \{0\} \cup \{n \in \mathbb{N} \mid n \ge 2\}$ and the limit is taken along $n \in S_{\mathcal{C}}$ (equivalently, $n \ge 2$) as $n \to \infty$.

## Depends on

- [Active-domain asymptotic probability and zero-one law](active-domain-asymptotic-probability-and-zero-one-law.md)
- [While and inflationary while query languages](while-and-inflationary-while-queries.md)
- [Partial and inflationary fixpoint logic](partial-and-inflationary-fixpoint-logic.md)

## Proof depends on

- [Active-domain zero-one law for constant-free relational calculus](active-domain-zero-one-law-for-relational-calculus.md): supplies only the dichotomy $\lim \mu_n(\sigma) \in \{0, 1\}$ for constant-free `CALC` sentences $\sigma$ in all three regimes (arity at least $2$, loopless directed graphs, and purely unary schemas). The proof of this page establishes the rest itself, with the compactness and Löwenheim–Skolem pages below: in each regime the extension axioms are almost surely true; a constant-free `CALC` sentence is almost surely true if and only if the countable model of those axioms satisfies it; and for each $k$ the automorphism group of that model has finitely many orbits on $k$-tuples.
- [Domain-independent calculus and relational algebra have the same expressive power](../relational-calculus/remaining-clauses-of-codd-s-theorem-safe-range-calculus-rela.md): translates each constant-free relational-algebra assignment in a `while` or `while+` program into a constant-free `CALC` formula.
- [Compactness theorem for first-order logic](../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md)
- [Downward Löwenheim–Skolem theorem](../../../Logic/model-theory/downward-lowenheim-skolem-theorem.md)

## Informally uses

- [Equivalence of while+ with CALC+μ+ and while with CALC+μ](equivalence-of-while-and-fixpoint-logics.md): Abiteboul, Hull and Vianu prove Theorem 17.3.8 by passing from `while` to $\mathrm{CALC}+\mu$, though the linked equivalence allows constants; separate constant-free arguments over automorphism orbits avoid that transfer.

## Related topics

- [Zero-one law for first-order logic](../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md): the classical first-order zero-one law for the labelled finite-structure measure on a fixed universe $\{1, \dots, n\}$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition, <http://webdam.inria.fr/Alice/pdfs/all.pdf>): Section 17.3, p. 441, Theorem 17.3.8, pp. 444-446, and Exercise 17.19, p. 461; Section 14.4, Theorem 14.4.7, p. 368 (single-fixpoint normal form used in the source's proof); Proposition 17.3.2, pp. 438-440, and Exercise 17.13, p. 461 (direct hyperplane and collapse arguments on unary schemas).
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's online copy, dated 7 February 2012, <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>): Section 12.1, p. 236 (vanishing asymptotic probability of isolated vertices), and Theorem 12.2 and Corollary 12.3, p. 237 (for fixed-point logics under the standard labelled finite-structure measure).
