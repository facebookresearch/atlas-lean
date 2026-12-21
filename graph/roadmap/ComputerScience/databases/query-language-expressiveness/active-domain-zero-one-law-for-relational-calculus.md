# Active-domain zero-one law for constant-free relational calculus

Let $\mathbf{R}$ be a finite nonempty database schema in which every relation symbol has arity at least $1$. Then constant-free relational calculus (`CALC`), evaluated under active-domain semantics over all finite instances of $\mathbf{R}$ (with no built-in order), has an active-domain zero-one law: for every constant-free `CALC` sentence $\sigma$ over $\mathbf{R}$, $\lim_{n \to \infty} \mu_n(\sigma)$ exists and equals either $0$ or $1$. The same holds on the class $\mathcal{C}$ of finite loopless directed graphs over a single binary relation symbol $G$, where $S_{\mathcal{C}} = \{0\} \cup \{n \in \mathbb{N} \mid n \ge 2\}$ and the limit is taken along $n \in S_{\mathcal{C}}$ (equivalently, $n \ge 2$) as $n \to \infty$.

## Depends on

- [Active-domain asymptotic probability and zero-one law](active-domain-asymptotic-probability-and-zero-one-law.md)
- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)

## Proof depends on

- [Zero-one law for first-order logic](../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md): supplies the unconditioned limit on schemas containing a relation symbol of arity at least $2$, transferred to $\mu_n$ by conditioning on the full-active-domain event $\mathrm{adom}(I) = \{1, \dots, n\}$ (whose complement, having an isolated label, has positive finite probability tending to $0$ as $n \to \infty$).
- [Compactness theorem for first-order logic](../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md): used in the extension-axiom proof for loopless directed graphs (conditioned on having no isolated vertices) and in the separate argument for purely unary schemas (where the unconditioned probability of full active domain tends to $0$).
- [Downward Löwenheim–Skolem theorem](../../../Logic/model-theory/downward-lowenheim-skolem-theorem.md): used with compactness to obtain the countable generic model for loopless directed graphs and purely unary schemas.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition, <http://webdam.inria.fr/Alice/pdfs/all.pdf>): Section 17.3, p. 441, Lemmas 17.3.5-17.3.6, pp. 442-444, Theorem 17.3.7, p. 444, and Exercise 17.19, p. 461.
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's online copy, dated 7 February 2012, <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>): Section 12.1, p. 236 (vanishing asymptotic probability of isolated vertices in random graphs) and Corollary 12.3, p. 237, and Section 12.2, extension axioms for arbitrary purely relational vocabularies, pp. 240-241 (for the standard labelled finite-structure measure).
