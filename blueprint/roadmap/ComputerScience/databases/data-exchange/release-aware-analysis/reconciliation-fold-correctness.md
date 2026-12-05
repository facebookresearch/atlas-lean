# Correctness of the reconciliation fold

The scan rejects exactly the inconsistent lists. On every other list it returns one entry per observed occasion with the exact payload and all its source pointers; equality of totals alone would be too weak a specification.

For every fixed deterministic decoder $D$ and finite pointer list $S$, assume the key, payload and pointer equality tests decide their mathematical equalities. Let $A_D(S)$ be the [reconciliation fold](pointer-reconciliation-fold.md). Then $A_D(S)=\mathsf{failed}$ if and only if $S$ is not [consistent](consistent-decoded-pointers.md). For every consistent $S$, one has $A_D(S)=\mathsf{ok}(C_S)$, with map equality understood by lookup at **every** key, including keys outside the output domain. Thus two lists with the same pointer set give equal terminal states, even when one replays a pointer or changes the iteration order.

## Proof idea

Induct on the processed prefix, using the invariant “failure iff inconsistent; otherwise the map is canonical for this prefix.” The empty list is consistent and has no fibers. Once a decode error or a conflicting pair has appeared it remains in every extension. From a consistent prefix, an error rejects; a fresh key opens its singleton fiber; an existing key with the same payload grows its fiber by exactly that pointer. For an unequal payload, nonemptiness of the old fiber supplies a conflicting witness. In all successful cases prove the lookup equation separately at the updated key and at every other key. Finally, consistency and all fibers depend only on pointer membership.

## Failure cases that separate implementations

A last-writer-wins map accepts two pointers with the same occasion but different units; the specification rejects them even when the counts match. A first-writer-wins map can return the correct numeric value on consistent input but lose the second source pointer. A decoder that consults different dictionaries at different visits invalidates replay invariance: the theorem fixes one decoder for the whole fold.

## Depends on

- [Consistency of decoded source pointers](consistent-decoded-pointers.md)
- [Agreement and source pointers at an occasion key](occasion-agreement-and-lineage.md)
- [Reconciling decoded pointers by a finite map fold](pointer-reconciliation-fold.md)

## Proof depends on

- [Consistency of decoded source pointers](consistent-decoded-pointers.md)
- [Agreement and source pointers at an occasion key](occasion-agreement-and-lineage.md)
- [Reconciling decoded pointers by a finite map fold](pointer-reconciliation-fold.md)
- [Functional dependencies hold exactly when there is no violating pair](../../functional-dependencies/holds-in-iff-not-exists-violation.md)

## Sources

- [Abiteboul, Hull and Vianu, *Foundations of Databases*, §8.2, Definition 8.2.1](https://webdam.di.ens.fr/Alice/pdfs/Chapter-8.pdf): the conflicting-pair test. [W3C, *XQuery 3.1*, §3.12.7](https://www.w3.org/TR/2017/REC-xquery-31-20170321/#id-group-by): the group consists of precisely its input members.
- [W3C, *XPath and XQuery Functions and Operators 3.1*, `fn:fold-left`](https://www.w3.org/TR/2017/REC-xpath-functions-31-20170321/#func-fold-left) and [`map:put`, §17.1.8](https://www.w3.org/TR/2017/REC-xpath-functions-31-20170321/#func-map-put): accumulator recursion and pointwise update. The invariant above derives the particular scan's specification from these rules.
