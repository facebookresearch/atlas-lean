# Separable degrees multiply in an algebraic tower step

Let $F\to E\to K$ be a tower of fields whose structure maps compose to the given $F\to K$, and suppose $E/F$ is algebraic. Write $s(B/A)$ for the cardinal dimension over $A$ of the relative separable closure of $A$ in $B$. Then $s(E/F)\,s(K/E)=s(K/F)$, with all three cardinals lifted to a common universe. This statement does not require $K/E$ to be algebraic.

## Idea

Let $S$ be the relative separable closure of $F$ in $E$, so $s(E/F)=[S:F]$. The [purely inseparable step](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Tower.lean#L145 "Field.sepDegree_eq_of_isPurelyInseparable") $E/S$ leaves the separable degree above it unchanged: $s(K/S)=s(K/E)$. The [separable step](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Tower.lean#L120 "Field.lift_rank_mul_lift_sepDegree_of_isSeparable") $S/F$ contributes its full degree: $[S:F]\,s(K/S)=s(K/F)$. Combining these identities gives the tower formula.

## Statements

- [The cardinal separable-degree formula in towers](the-cardinal-separable-degree-formula-in-towers.md) — `Field.lift_sepDegree_mul_lift_sepDegree_of_isAlgebraic`.
