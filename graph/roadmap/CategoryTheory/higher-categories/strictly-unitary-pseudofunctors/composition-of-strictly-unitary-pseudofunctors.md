# Composition of strictly unitary pseudofunctors

Let $F:B\to C$ and $G:C\to D$ be strictly unitary pseudofunctors
between bicategories. Their composite $GF:B\to D$ is strictly unitary.
It acts by $x\mapsto G(Fx)$ on objects and by the composite of the two
hom-category functors on one-cells and two-cells.

Write $1_x$ for an identity one-cell and $f;g$ for $f:x\to y$ followed
by $g:y\to z$. Write $I^F_x:F(1_x)\cong 1_{Fx}$ and
$M^F_{f,g}:F(f;g)\cong Ff;Fg$ for the comparisons of $F$, and likewise
for $G$. The comparisons of $GF$ are the following composites of
isomorphisms:

$$
GF(1_x)\xrightarrow{G(I^F_x)}G(1_{Fx})
\xrightarrow{I^G_{Fx}}1_{GFx},
$$

$$
GF(f;g)\xrightarrow{G(M^F_{f,g})}G(Ff;Fg)
\xrightarrow{M^G_{Ff,Fg}}GFf;GFg.
$$

The first comparison is the isomorphism induced by the equality
$GF(1_x)=1_{GFx}$.

## Sources

- Mathlib, [`CategoryTheory.StrictlyUnitaryPseudofunctor.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Functor/StrictlyUnitary.lean#L350-L362).
