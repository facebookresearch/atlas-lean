# Equinumerous uncountable algebraically closed fields of characteristic zero are isomorphic

Let $K,L$ be algebraically closed fields of characteristic zero. If $|K|>\aleph_0$ and a bijection between the underlying sets of $K$ and $L$ exists, then a ring isomorphism $K\to L$ exists. The original bijection need not preserve the field operations, and the two fields may lie in different universes.

## Idea

The given bijection need not respect addition. It is the size comparison, rather than that particular map, which the classification uses to match the two fields. See the [pinned proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Classification.lean#L160 "IsAlgClosed.ringEquiv_of_equiv_of_charZero").

## Statements

- [A field isomorphism from equinumerosity in characteristic zero](a-field-isomorphism-from-equinumerosity-in-chara.md) — `IsAlgClosed.ringEquiv_of_equiv_of_charZero`.
