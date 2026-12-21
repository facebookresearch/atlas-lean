# Implication of embedded dependencies

In the logical framework of Abiteboul, Hull and Vianu (Section 10.1), a dependency over one relation is a first-order
sentence $\forall \bar x\,(\varphi(\bar x) \to \exists \bar z\, \psi(\bar y))$ whose atoms have only variables as
arguments, where $\varphi$ is a conjunction of relation atoms using all of $\bar x$, $\psi$ is a nonempty conjunction of
relation and equality atoms, $\bar z$ lists the variables of $\psi$ not in $\bar x$, and no equality atom involves a
variable of $\bar z$. It is full when $\bar z$ is empty and embedded otherwise, and typed when its variables can be
assigned to columns so that each occurs only in its column and equalities relate variables of the same column. Typed
template dependencies and embedded multivalued dependencies are typed dependencies of this kind.

For full dependencies, finite and unrestricted implication coincide and are decidable
([Implication of full dependencies is decidable](../implication-of-full-dependencies-is-decidable.md)). For embedded
dependencies the book summarizes the picture in Theorem 10.1.2(2): for typed dependencies, and already for embedded
multivalued dependencies, finite and unrestricted implication do not coincide and both are undecidable; finite
implication is not recursively enumerable and unrestricted implication is not co-recursively enumerable. For untyped
dependencies the book points to functional and inclusion dependencies, which are dependencies of this kind, and to its
Theorem 9.2.4
([Finite and unrestricted implication of functional and inclusion dependencies are undecidable](../implication-of-functional-and-inclusion-dependencies-is-undecidable.md)).
The pages below state the typed results in the setting of the original papers: Vardi (1984) for typed template
dependencies, and for embedded multivalued dependencies Herrmann's 2006 corrigendum, which completes the proof of his
1995 paper.

- [Template and equality-generating dependencies](template-dependency.md)
- [Embedded multivalued dependency](embedded-multivalued-dependency.md)
- [Implication of template and equality-generating dependencies is recognizable and finite implication is co-recognizable](implication-of-template-dependencies-is-recognizable.md)
- [Embedded multivalued dependencies as template dependencies](embedded-multivalued-dependencies-as-template-dependencies.md)
- [Implication of typed template and equality-generating dependencies is undecidable](implication-of-typed-template-and-equality-generating-dependencies-is-undecidable.md)
- [Eliminating equality-generating dependencies from an implication](eliminating-equality-generating-dependencies.md)
- [Implication and finite implication of typed template dependencies are undecidable](implication-of-typed-template-dependencies-is-undecidable.md)
- [Implication of embedded multivalued dependencies from premises with functional dependencies is undecidable](implication-of-emvds-with-functional-dependency-premises-is-undecidable.md)
- [Eliminating functional dependencies from an implication of an embedded multivalued dependency](eliminating-functional-dependencies-from-emvd-implications.md)
- [Implication and finite implication of embedded multivalued dependencies are undecidable](implication-of-embedded-multivalued-dependencies-is-undecidable.md)
- [Finite and unrestricted implication of typed template dependencies differ](finite-and-unrestricted-implication-of-typed-template-dependencies-differ.md)
- [Finite and unrestricted implication of embedded multivalued dependencies differ](finite-and-unrestricted-implication-of-embedded-multivalued-dependencies-differ.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <https://webdam.di.ens.fr/Alice/pdfs/all.pdf>, Section 10.1 (pp. 217–220: dependencies on p. 217, embedded multivalued dependencies as typed dependencies on p. 218, finite and unrestricted implication on pp. 219–220, with the pointer to Theorem 9.2.4 on p. 220), Theorem 10.1.2 (p. 220), Theorem 9.2.4 (pp. 199–200, functional and inclusion dependencies considered together), and the bibliographic notes to Chapter 10 (template dependencies as the typed single-head tuple-generating dependencies on p. 233, the original undecidability results on p. 234).
