# The unit of a composite adjunction

Let $C,D,E$ be categories. Consider two adjunctions in the sense of [Adjunction between functors](adjunction.md): $P_1 \dashv U_1$ and $P_2 \dashv U_2$, with $P_1:C\to D$, $U_1:D\to C$, $P_2:D\to E$ and $U_2:E\to D$. Write $\eta^1$ and $\eta^2$ for their units and $\eta$ for the unit of the composite adjunction $P_2 P_1 \dashv U_1 U_2$. For every object $X$ of $C$,

$$
\eta_X = U_1(\eta^2_{P_1 X}) \circ \eta^1_X
\colon X \longrightarrow U_1 U_2 P_2 P_1 X.
$$

## Sources

- Mathlib, [`CategoryTheory.Adjunction.comp_unit_app`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Basic.lean#L568-L570) in `Mathlib.CategoryTheory.Adjunction.Basic`.
