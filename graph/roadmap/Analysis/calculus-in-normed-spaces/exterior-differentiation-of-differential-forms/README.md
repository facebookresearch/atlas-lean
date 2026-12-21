# Exterior differentiation of differential forms

Let $E,F$ be normed spaces over a nontrivially normed field. For an $F$-valued $n$-form $ω$ on $E$, its exterior derivative at $x$ alternates the Fréchet derivative of the coefficient map: on $v_0,…,v_n$ it sums $(-1)^i(Dω(x)[v_i])(v_0,…,\widehat v_i,…,v_n)$ over $0≤i≤n$, omitting the marked vector. The total Fréchet derivative used here is zero at a point of nondifferentiability.

## Idea

Differentiating introduces one additional vector slot. Alternating across that slot and the original slots makes the result an alternating form again.

## Statements

- [Alternating the derivative of a form](alternating-the-derivative-of-a-form.md) (`extDeriv`)

## In Mathlib

- [Evaluating the exterior derivative on varying vector fields](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/DifferentialForm/VectorField.lean#L144 "extDeriv_apply_vectorField") (`Analysis/Calculus/DifferentialForm/VectorField`)
