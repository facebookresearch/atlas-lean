# Effective epimorphisms

For a category $\mathcal C$ and $f:Y\to X$, `EffectiveEpi f` means there
is effective-descent data: for every $e:Y\to W$ that coequalizes every
pair $g_1,g_2:Z\to Y$ coequalized by $f$, the data assign $d:X\to W$
with $d\circ f=e$, and every such factorization equals $d$.
Equivalently the class contains a nonempty `EffectiveEpiStruct f` with
its `desc`, `fac` and `uniq` fields. No finite-limit assumption is imposed
in this definition.

All laws and assertions are uniform in generalized elements and parameters.

## Sources

- Mathlib,
  [`CategoryTheory.EffectiveEpi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EffectiveEpi/Basic.lean#L70
  "CategoryTheory.EffectiveEpi"), `Mathlib.CategoryTheory.EffectiveEpi.Basic`, lines 48–72 at the
  pinned revision.
