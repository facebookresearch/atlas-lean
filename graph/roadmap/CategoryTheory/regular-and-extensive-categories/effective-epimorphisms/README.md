# Effective epimorphisms

An arrow $f:Y\to X$ is an effective epimorphism if the following descent property holds. For any $e:Y\to W$ for which $eg_1=eg_2$ whenever $fg_1=fg_2$ for parallel $g_1,g_2:Z\to Y$ from any object $Z$, there is a unique $d:X\to W$ with $df=e$.

## Idea

The test compares all parallel arrows that $f$ identifies, so it can be used without assuming a kernel-pair object exists.

## Statements

- [Effective epimorphisms: definition](statement.md) (`CategoryTheory.EffectiveEpi`)

## In Mathlib

- [Split epimorphisms are effective (`EffectiveEpi`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EffectiveEpi/Comp.lean#L71 "CategoryTheory.IsSplitEpi.EffectiveEpi")
- [The coproduct map of an effective epimorphic family (`effectiveEpiStructIsColimitDescOfEffectiveEpiFamily`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EffectiveEpi/Coproduct.lean#L34 "CategoryTheory.effectiveEpiStructIsColimitDescOfEffectiveEpiFamily")
- [Effectivity of a family in an extensive category (`effectiveEpi_desc_iff_effectiveEpiFamily`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EffectiveEpi/Extensive.lean#L27 "CategoryTheory.effectiveEpi_desc_iff_effectiveEpiFamily")
- [Functors preserving effective epimorphisms (`PreservesEffectiveEpis`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EffectiveEpi/Preserves.lean#L96 "CategoryTheory.Functor.PreservesEffectiveEpis")
