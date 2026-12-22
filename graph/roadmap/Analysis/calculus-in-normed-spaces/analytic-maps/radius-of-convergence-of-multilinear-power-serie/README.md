# Radius of convergence of multilinear power series

Let $E,F$ be normed spaces over a nontrivially normed field $K$. For a formal series with continuous multilinear coefficients $p_n$, its radius is the supremum in $[0,∞]$ of the nonnegative real numbers $r$ for which there is a real $C$ with $‖p_n‖r^n≤C$ for every natural $n$.

## Idea

A radius tests the size of every homogeneous degree at once. Testing a smaller radius introduces a decaying geometric factor, which is why bounded coefficients at one scale control convergence at smaller scales.

## Statements

- [The radius from uniform coefficient bounds](the-radius-from-uniform-coefficient-bounds.md) (`FormalMultilinearSeries.radius`)

## In Mathlib

- [Recovering the radius from the lower limit of inverse coefficient roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/RadiusLiminf.lean#L37 "FormalMultilinearSeries.radius_eq_liminf") (`Analytic/RadiusLiminf`)
