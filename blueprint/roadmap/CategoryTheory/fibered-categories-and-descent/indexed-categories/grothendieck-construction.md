# Contravariant Grothendieck construction

Let $\mathcal S$ be a category and let
$F:\operatorname{LocallyDiscrete}(\mathcal S^{\mathrm{op}})\to\mathbf{Cat}$ be a
pseudofunctor. The **CoGrothendieck construction** $\int^{c}F$ has objects $(A,X)$,
where $A\in\mathcal S$ and $X\in F(A)$, and morphisms

$$
(f,u):(A,X)\longrightarrow(B,Y),\qquad
f:A\to B,\quad u:X\to F(f^{\mathrm{op}})(Y).
$$

Its identities use the inverse of $F$'s identity comparison. For composable $(f,u)$ and
$(g,v)$, its base component is $g\circ f$, and its fibre component is

$$
X\xrightarrow{u}F(f^{\mathrm{op}})Y
\xrightarrow{F(f^{\mathrm{op}})(v)}F(f^{\mathrm{op}})F(g^{\mathrm{op}})Z
\xrightarrow{(F.\mathrm{mapComp}_{g^{\mathrm{op}},f^{\mathrm{op}}})^{-1}}
F((g\circ f)^{\mathrm{op}})Z.
$$

The projection `CoGrothendieck.forget` sends objects and morphisms to their base
components. It is a fibered category, with the canonical cartesian lift
$(f,1):(A,F(f^{\mathrm{op}})Y)\to(B,Y)$. No pullbacks or topos structure on the base
are required.

## Sources

- Mathlib, [`CategoryTheory.Pseudofunctor.CoGrothendieck`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Grothendieck.lean#L234 "CategoryTheory.Pseudofunctor.CoGrothendieck"),
  `Mathlib.CategoryTheory.Bicategory.Grothendieck`; the hom/category structure is at
  lines 250–309 and the projection at line 315.
- Mathlib, [`cartesianLift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Grothendieck.lean#L41)
  and the [`IsFibered` instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Grothendieck.lean#L76),
  for the canonical lifts of the projection.
