# Lindenbaum's lemma for propositional natural deduction

Let $T$ be a theory. Every set
$S$ of propositions that is consistent relative to $T$ is contained in a set $M$ that is
consistent relative to $T$ and not properly contained in any other set consistent relative to
$T$.

## Remarks

Maximality is under inclusion among the sets that are consistent relative to the same $T$. It does not assert a greatest set or a unique extension. Each use of inconsistency needs only a finite context. This is why taking the union of a nonempty chain preserves relative consistency in the formal Zorn argument; no enumeration of the atom type is assumed.

See [The consistency predicate](consistent-with.md).

## Sources

- [`Cslib.Logic.LegacyPL.Theory.exists_maximal_consistentWith`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L94-L101), the exact formal statement and proof.
- D. van Dalen, *Logic and Structure*, 4th ed., corrected second printing (2008), §1.5, Definition 1.5.6 and Lemma 1.5.7 (maximal consistent extension). The textbook construction enumerates the propositions of its countable language; the linked theorem uses Zorn’s lemma for an arbitrary atom type with decidable equality and a distinguished falsum.
