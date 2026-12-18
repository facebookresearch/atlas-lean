# Active-domain zero-one law for constant-free while and fixpoint queries

Let $\mathbf{R}$ be a finite nonempty database schema in which every relation symbol has arity at least $1$. Every constant-free `while` sentence $q$ over $\mathbf{R}$ (that is, every total constant-free Boolean `while` query, and equivalently every total constant-free Boolean $\mathrm{CALC}+\mu$ query), evaluated over all finite instances of $\mathbf{R}$ (with no built-in order), is either almost surely true or almost surely false under the active-domain measure: $\lim_{n \to \infty} \mu_n(q)$ exists and equals either $0$ or $1$. Consequently, every constant-free fixpoint (`while+` or $\mathrm{CALC}+\mu^+$) sentence over $\mathbf{R}$ is either almost surely true or almost surely false. The same holds on the class of finite loopless directed graphs over a single binary relation symbol $G$ (with $\mu_n$ defined for $n = 0$ and all $n \ge 2$).

## Depends on

- [Active-domain asymptotic probability and zero-one law](active-domain-asymptotic-probability-and-zero-one-law.md)
- [While and inflationary while query languages](while-and-inflationary-while-queries.md)
- [Partial and inflationary fixpoint logic](partial-and-inflationary-fixpoint-logic.md)

## Proof depends on

- [Equivalence of while+ with CALC+μ+ and while with CALC+μ](equivalence-of-while-and-fixpoint-logics.md)
- [Active-domain zero-one law for constant-free relational calculus](active-domain-zero-one-law-for-relational-calculus.md)
- [Compactness theorem for first-order logic](../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md)
- [Downward Löwenheim–Skolem theorem](../../../Logic/model-theory/downward-lowenheim-skolem-theorem.md)

## Related topics

- [Zero-one law for first-order logic](../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md): the classical first-order zero-one law for the labelled finite-structure measure on a fixed universe $\{1, \dots, n\}$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition, <http://webdam.inria.fr/Alice/pdfs/all.pdf>): Section 17.3, p. 441, Theorem 17.3.8, pp. 444-446, and Exercise 17.19, p. 461; Section 14.4, Theorem 14.4.7, p. 368 (single-fixpoint normal form used in the source's proof).
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's online copy, dated 7 February 2012, <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>): Section 12.1, Theorem 12.2 and Corollary 12.3, p. 237 (for fixed-point logics under the standard labelled finite-structure measure).
