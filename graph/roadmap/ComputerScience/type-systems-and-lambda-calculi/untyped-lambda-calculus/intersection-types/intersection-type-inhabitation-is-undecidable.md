# Urzyczyn: intersection type inhabitation is undecidable

Unlike simple types, intersection types have an undecidable inhabitation problem. Whether a given intersection type is the type of some closed lambda term can be semidecided by searching for a derivation, but not decided. Equivalently, emptiness is co-r.e. and undecidable.

**Theorem (Urzyczyn, 1999).** Fix a countably infinite set of type variables. Intersection types are given by the grammar $\tau ::= \alpha \mid \tau \to \tau \mid \tau \wedge \tau$, with $\alpha$ a type variable; no constant $\omega$ and no quantifiers are allowed, and types are represented as finite syntax trees. Type assignment is the system D: rules for variables, $\to$-introduction, $\to$-elimination, $\wedge$-introduction and $\wedge$-elimination, with no subtyping. The inhabitation problem asks, for an input type $\tau$, whether there is a closed lambda term $M$ with $\vdash_D M : \tau$. Then:

(i) inhabitation is recursively enumerable, because derivations are finite and their validity is decidable, so enumerating pairs of terms and candidate derivations semidecides it;

(ii) inhabitation is undecidable.

Hence the set of inhabited types is r.e. but not co-r.e., and the emptiness problem (is there no such $M$) is co-r.e. but not r.e.

## Expansion

Part (i) is immediate from the effective syntax. Part (ii) is a computable reduction from an undecidable machine problem: each machine $\mathcal{M}$ is mapped to a type $\tau_{\mathcal{M}}$ that is inhabited if and only if $\mathcal{M}$ accepts. The proof works with normal inhabitants. Every term typable in D is strongly normalizing, and typing in D is preserved by reduction, so if $\tau$ is inhabited at all it has a $\beta$-normal inhabitant. The generation (inversion) lemma for D then makes the search for a normal inhabitant of $\tau_{\mathcal{M}}$ follow the computations of $\mathcal{M}$. The intersections in $\tau_{\mathcal{M}}$ force one inhabitant to satisfy several typing constraints at once, which is what makes this search more expressive than simple-type inhabitation, a PSPACE-complete problem.

Bounds on the rank of the types needed for undecidability come from later work and are not part of this statement.

Key unstated prerequisites needed before this node is ready for formalization:

- The system D, its generation lemma and subject reduction.
- Strong normalization of terms typable in D, used to restrict the search to normal inhabitants.
- The machine model used as the source of the reduction, with its undecidable acceptance problem.
- The construction of $\tau_{\mathcal{M}}$ and both directions of its correctness.

## Depends on

- [The intersection type system D](intersection-type-system-d.md)

## Proof depends on

- [The intersection type system D](intersection-type-system-d.md)
- [Subject reduction and subject expansion for intersection types](subject-reduction-and-expansion-for.md)
- [Strongly normalizing terms are the terms typable in system D](strongly-normalizing-terms-are-typable-in-d.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- P. Urzyczyn, "The emptiness problem for intersection types", *Journal of Symbolic Logic* 64(3) (1999), 1195–1215, [https://doi.org/10.2307/2586625](https://doi.org/10.2307/2586625) (the main theorem: undecidability of inhabitation, equivalently of emptiness, for intersection types without the universal type).
