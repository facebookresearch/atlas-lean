# The counit of a composite adjunction

Let $C,D,E$ be categories. Consider two adjunctions in the sense of [Adjunction between functors](adjunction.md): $P_1 \dashv U_1$ and $P_2 \dashv U_2$, with $P_1:C\to D$, $U_1:D\to C$, $P_2:D\to E$ and $U_2:E\to D$. Write $\varepsilon^1$ and $\varepsilon^2$ for their counits and $\varepsilon$ for the counit of the composite adjunction $P_2 P_1 \dashv U_1 U_2$. For every object $Z$ of $E$,

$$
\varepsilon_Z = \varepsilon^2_Z \circ P_2(\varepsilon^1_{U_2 Z})
\colon P_2 P_1 U_1 U_2 Z \longrightarrow Z.
$$

## Sources

- Mathlib, [`CategoryTheory.Adjunction.comp_counit_app`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Basic.lean#L573-L575) in `Mathlib.CategoryTheory.Adjunction.Basic`.
