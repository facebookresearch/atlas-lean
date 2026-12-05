# Frobenius morphism of an adjunction

Let $\mathcal C,\mathcal D$ be categories in the same hom-universe with chosen cartesian
monoidal structures, and let $L:\mathcal D\to\mathcal C$ be left adjoint to
$F:\mathcal C\to\mathcal D$, with counit $\epsilon:LF\to1_{\mathcal C}$.
For fixed $A\in\mathcal C$, the **Frobenius morphism** is the natural transformation in
$B\in\mathcal D$ with component

$$
L(FA\times B)\xrightarrow{\mathrm{prodComparison}_L}LFA\times LB
\xrightarrow{\epsilon_A\times1}A\times LB.
$$

Neither closedness nor product preservation by $L$ is required to define this map. The
product ordering here is the Mathlib ordering: $FA$ and $A$ are the first factors.

## Sources

- Mathlib, [`CategoryTheory.frobeniusMorphism`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Functor.lean#L58 "CategoryTheory.frobeniusMorphism"),
  `Mathlib.CategoryTheory.Monoidal.Closed.Functor`.
