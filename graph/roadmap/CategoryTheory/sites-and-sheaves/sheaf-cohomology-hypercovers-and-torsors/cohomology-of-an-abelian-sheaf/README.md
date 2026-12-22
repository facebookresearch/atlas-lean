# Cohomology of an abelian sheaf

Let F be a sheaf of abelian groups in universe w on (C,J). Assume left exact sheafification of such presheaves exists and the sheaf category admits Ext with values in universe v. For natural n, the degree-n cohomology of F is the type in v given by Extⁿ from the constant sheaf on the integers (lifted to w) to F.

## Idea

In degree zero, a map out of the integers is specified by the image of one. Higher Ext groups extend this global-sections construction to higher degrees.

## Statements

- [Cohomology of an abelian sheaf](statement.md) — `CategoryTheory.Sheaf.H`.

## In Mathlib

- [The exact sequence for a short exact sequence of coefficient sheaves — `CategoryTheory.Sheaf.H.longSequence_exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/ExactSequences.lean#L79 "CategoryTheory.Sheaf.H.longSequence_exact")
