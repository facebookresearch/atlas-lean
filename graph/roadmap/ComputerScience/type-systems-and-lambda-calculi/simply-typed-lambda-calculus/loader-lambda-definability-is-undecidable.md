# Loader: lambda definability is undecidable

No algorithm decides, given a simple type and an element of its interpretation in the full type hierarchy over a fixed finite base set, whether that element is the denotation of a closed simply typed term. The problem is uniform: the type is part of the input.

**Theorem (Loader, 2001).** Fix a finite set $X$ with $|X| \ge 7$. Simple types are built from one base type $o$ by $\to$. The full type hierarchy over $X$ sets $D_o = X$ and $D_{\sigma \to \tau} = D_\tau^{D_\sigma}$, the set of all functions; each $D_\sigma$ is finite, and its elements are given as finite tables. A closed Church-style simply typed term $M : \sigma$ (no constants) has a denotation $[\![M]\!] \in D_\sigma$. The definability problem for $X$ takes as input a type $\sigma$ and an element $f \in D_\sigma$, and asks whether $f = [\![M]\!]$ for some closed term $M : \sigma$. This problem is recursively enumerable and undecidable. Equivalently, the set of pairs $(\sigma, f)$ with $f$ definable is r.e. but not co-r.e.

For each single fixed type $\sigma$ the question is trivially decidable, since $D_\sigma$ is finite and any subset of it is given by a finite table. The undecidability lies in the uniformity over $\sigma$.

## Expansion

Membership is r.e. because one can enumerate closed terms of type $\sigma$ and compute their denotations in the finite hierarchy. Undecidability is proved by reducing the word problem for semi-Thue systems, that is, reachability for string rewriting, to definability. Given a rewriting system and two words, one builds a type $\sigma$, whose size depends on the instance, and an element $f \in D_\sigma$. Elements of $X$ code letters and markers, and $f$ is chosen so that a closed term denoting $f$ must behave like a sequence of legal rewriting steps. One direction builds a defining term from a derivation. The other reads a derivation off the normal form of any defining term, using normalization and the finiteness of the hierarchy to control what a closed term can do. The bound $|X| \ge 7$ is what the coding uses.

This result concerns definability in the full set-theoretic hierarchy over a finite base. Loader's separate theorem on observational equivalence in finitary PCF is a different result.

Key unstated prerequisites needed before this node is ready for formalization:

- The finite full type hierarchy over $X$, the denotation of closed simply typed terms in it, and its effective presentation by finite tables.
- Normalization of the simply typed lambda calculus, used to restrict attention to $\beta\eta$-normal defining terms.
- Undecidability of reachability for semi-Thue (string rewriting) systems.
- The coding of a rewriting instance as a pair $(\sigma, f)$, with both directions of the correctness proof.

## Depends on

- [Denotation of simple types](../denotational-semantics-of-the-simply-typed-lambd/denote.md)
- [Denotation of an STLC term](../denotational-semantics-of-the-simply-typed-lambd/denote-2.md)

## Proof depends on

- [Denotation of simple types](../denotational-semantics-of-the-simply-typed-lambd/denote.md)
- [Denotation of an STLC term](../denotational-semantics-of-the-simply-typed-lambd/denote-2.md)
- [Reachability for string rewriting is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-sr.md)

## Sources

- R. Loader, "The undecidability of λ-definability", in *Logic, Meaning and Computation: Essays in Memory of Alonzo Church*, Kluwer, 2001, 331–342, [https://doi.org/10.1007/978-94-010-0526-5_15](https://doi.org/10.1007/978-94-010-0526-5_15) (the main theorem: undecidability of λ-definability in the full type hierarchy over a finite base set, by reduction from the word problem for semi-Thue systems).
