# Equinumerous uncountable algebraically closed fields of characteristic zero are isomorphic

Let $K,L$ be algebraically closed fields of characteristic zero. If $|K|>\aleph_0$ and a bijection between the underlying sets of $K$ and $L$ exists, then a ring isomorphism $K\to L$ exists. The original bijection need not preserve the field operations, and the two fields may lie in different universes.

## Idea

Choose a transcendence basis for each field. Because the fields are uncountable and the prime field is countable, each basis has the same cardinality as its field. A bijection between the bases then gives a [field isomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Classification.lean#L160 "IsAlgClosed.ringEquiv_of_equiv_of_charZero"); the original bijection of underlying sets is used only to compare sizes.

## Statements

- [A field isomorphism from equinumerosity in characteristic zero](a-field-isomorphism-from-equinumerosity-in-chara.md) — `IsAlgClosed.ringEquiv_of_equiv_of_charZero`.
