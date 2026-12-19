# Effective epimorphisms: definition

An arrow $f:Y\to X$ is an effective epimorphism if the following descent property holds. For any $e:Y\to W$ for which $eg_1=eg_2$ whenever $fg_1=fg_2$ for parallel $g_1,g_2:Z\to Y$ from any object $Z$, there is a unique $d:X\to W$ with $df=e$.

Source: Mathlib, [`CategoryTheory.EffectiveEpi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EffectiveEpi/Basic.lean#L70 "CategoryTheory.EffectiveEpi").
