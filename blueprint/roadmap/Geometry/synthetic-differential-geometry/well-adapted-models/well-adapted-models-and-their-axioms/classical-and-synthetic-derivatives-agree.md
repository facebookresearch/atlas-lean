# Classical and synthetic derivatives agree

Let i: Mf → E satisfy Axioms A and B of a well-adapted model and put R = i(ℝ).
Axiom B for the dual numbers W = ℝ[ε] is the Kock–Lawvere axiom, so every
morphism Rⁿ → R in E has synthetic partial derivatives; Axiom A identifies
i(ℝⁿ) with Rⁿ. For every smooth
g: ℝⁿ → ℝ and j = 1,…,n,

$$
i\Bigl(\frac{\partial g}{\partial x_j}\Bigr)=\partial_j\bigl(i(g)\bigr)
\qquad\text{as morphisms } R^n\to R .
$$

Consequently i commutes with the Jacobian: for dg(x,y) = Σⱼ ∂g/∂x_j(x)·y_j,
i(dg) = d(i(g)) as morphisms Rⁿ × Rⁿ → R. For n = 1 this says
i(f′) = (i(f))′ for every smooth f: ℝ → ℝ.

## Depends on

- [Well-adapted model](well-adapted-model.md)
- [The derivative of a map of the line](../../kock-lawvere-axiom/the-kock-lawvere-axiom/derivative.md)
- [C^n maps between normed spaces](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/cont-diff.md)

## Proof depends on

- [Hadamard's lemma](../../../../Analysis/real-functions/multivariable-calculus/taylor-s-theorem-in-several-variables/exists-cont-diff-on-eq-add-sum-basis.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [The general Kock–Lawvere axiom](../../kock-lawvere-axiom/spectra-of-weil-algebras/general-kock-lawvere-axiom.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Theorems III.3.2 and III.3.3.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
