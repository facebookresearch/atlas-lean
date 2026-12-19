# The product of all units of an integral domain with finite unit group is minus one

Let $K$ be a commutative integral domain and suppose its unit group $K^\times$ is finite. The product in that group of every unit, taken once, is $-1$. Finiteness is imposed on the units, not on all of $K$.

## Idea

Pair each unit with its inverse. The two factors cancel in the total product unless the unit is its own inverse; those exceptional factors account for the sign. See the [pinned proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L107 "FiniteField.prod_univ_units_id_eq_neg_one").

## Statements

- [Multiplying all units in a domain with finitely many units](multiplying-all-units-in-a-domain-with-finitely.md) — `FiniteField.prod_univ_units_id_eq_neg_one`.
