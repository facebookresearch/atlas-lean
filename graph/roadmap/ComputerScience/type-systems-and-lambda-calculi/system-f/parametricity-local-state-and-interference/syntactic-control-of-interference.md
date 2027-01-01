# Syntactic Control of Interference

*Syntactic Control of Interference* (SCI) is an affine substructural type discipline for Algol-like languages that enforces statically that distinct identifiers do not alias mutable storage, guaranteeing non-interference between a procedure and its arguments without runtime checks.

In SCI, typing contexts $\Gamma$ disallow unrestricted contraction across *active* (state-mutating) identifiers, using an affine function-application rule that splits active bindings into disjoint sub-contexts:

$$\frac{\Gamma \vdash f : \theta_1 \multimap \theta_2 \qquad \Delta \vdash e : \theta_1}{\Gamma \cup \Delta \vdash f(e) : \theta_2} \qquad (\mathrm{dom}(\Gamma) \cap \mathrm{dom}(\Delta) \text{ contains only passive identifiers, with equal types in } \Gamma \text{ and } \Delta).$$

The context $\Gamma \cup \Delta$ merges the two bindings of a shared passive identifier into one.

Because active identifiers cannot appear in both $f$ and $e$, a call $p(x)$ cannot suffer from covert aliasing between a parameter $x$ and a global variable captured by $p$. *Passive* types (read-only expressions and pure functions that perform no assignments) admit contraction safely because two concurrent or interleaved readers cannot interfere with one another.

## Depends on

- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Proof depends on

None.

## Sources

- J. C. Reynolds, "Syntactic Control of Interference", *Proceedings of POPL 1978*, ACM, 1978, pp. 39–46, [DOI 10.1145/512760.512766](https://doi.org/10.1145/512760.512766), Sections 1–4.
- J. C. Reynolds, "Syntactic Control of Interference, Part 2", *Proceedings of ICALP 1989*, LNCS 372, Springer, 1989, pp. 704–722, [DOI 10.1007/BFb0035793](https://doi.org/10.1007/BFb0035793), Sections 2–4.
