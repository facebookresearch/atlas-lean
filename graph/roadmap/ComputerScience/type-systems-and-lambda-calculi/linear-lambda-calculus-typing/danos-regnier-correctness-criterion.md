# Danos–Regnier correctness criterion for proof nets

A graph of multiplicative links is a proof exactly when every way of switching its par links leaves a tree: acyclicity and connectedness of all switchings characterize sequentializability.

**Theorem (Danos and Regnier, 1989).** Let a proof structure for multiplicative linear logic be a finite graph built from axiom, cut, tensor and par links whose conclusions are labelled by formulas in the usual way. A switching of a proof structure chooses, for each par link, exactly one of its two premises and deletes the edge to the other. Then a proof structure is a proof net, that is, it is the image of some cut-free (or cut-containing) sequent calculus derivation of its conclusions, if and only if every switching graph is acyclic and connected. The criterion is decidable in time polynomial in the size of the structure, and sequentialization can be computed from it.

## Expansion

A formalization needs proof structures as graphs with typed links, the notion of switching, and the sequentialization theorem in both directions. The easy direction shows that a structure coming from a derivation has all switchings acyclic and connected, by induction on the derivation. The hard direction is sequentialization: given a structure all of whose switchings are trees, one locates a splitting tensor link or a terminal par link and applies the induction hypothesis to the pieces.

The splitting lemma is the technical core and requires an argument on the number of connected components created by removing a tensor link under each switching.

Key unstated prerequisites needed before this node is ready for formalization:

- Proof structures and proof nets for multiplicative linear logic, with the link typing discipline.
- Switchings of a proof structure and the induced undirected graphs.
- The splitting tensor lemma used to sequentialize a structure satisfying the criterion.

## Depends on

- [Cut elimination for original classical linear logic proofs](../../../Logic/proof-theory/cut-elimination-for-classical-linear-logic/canonical-pinned-api-for-the-upstream-cll-cut-el/cut-elim.md)

## Proof depends on

- [Cut elimination for original classical linear logic proofs](../../../Logic/proof-theory/cut-elimination-for-classical-linear-logic/canonical-pinned-api-for-the-upstream-cll-cut-el/cut-elim.md)
- [Girard's translation](../../../Logic/proof-theory/girard-s-translation-into-linear-logic/translate.md)
- [Typing](typing.md)

## Sources

- V. Danos and L. Regnier, The structure of multiplicatives, Archive for Mathematical Logic 28(3) (1989), 181–203, [https://doi.org/10.1007/bf01622878](https://doi.org/10.1007/bf01622878) (main theorem).
