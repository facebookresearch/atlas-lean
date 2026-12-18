# Active-domain zero-one law for constant-free relational calculus

Let $\mathbf{R}$ be a finite nonempty database schema in which every relation symbol has arity at least $1$. Then constant-free relational calculus (`CALC`), evaluated under active-domain semantics over all finite instances of $\mathbf{R}$ (with no built-in order), has an active-domain zero-one law: for every constant-free `CALC` sentence $\sigma$ over $\mathbf{R}$, $\lim_{n \to \infty} \mu_n(\sigma)$ exists and equals either $0$ or $1$. The same holds on the class of finite loopless directed graphs over a single binary relation symbol $G$ (with $\mu_n$ defined for $n = 0$ and all $n \ge 2$).

## Depends on

- [Active-domain asymptotic probability and zero-one law](active-domain-asymptotic-probability-and-zero-one-law.md)
- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)

## Proof depends on

- [Compactness theorem for first-order logic](../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md)
- [Downward Löwenheim–Skolem theorem](../../../Logic/model-theory/downward-lowenheim-skolem-theorem.md)

## Related topics

- [Zero-one law for first-order logic](../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md): the classical first-order zero-one law for the labelled finite-structure measure on a fixed universe $\{1, \dots, n\}$, rather than the active-domain measure $\mathrm{adom}(I) = \{1, \dots, n\}$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition, <http://webdam.inria.fr/Alice/pdfs/all.pdf>): Section 17.3, p. 441, Lemmas 17.3.5-17.3.6, pp. 442-444, Theorem 17.3.7, p. 444, and Exercise 17.19, p. 461.
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's online copy, dated 7 February 2012, <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>): Section 12.1, Corollary 12.3, p. 237, and Section 12.2, extension axioms for arbitrary purely relational vocabularies, pp. 240-241 (for the standard labelled finite-structure measure).
