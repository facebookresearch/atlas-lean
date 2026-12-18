# Filtered colimits of ind-objects

Let $C$ have morphisms in universe $v$, and let $I$ be a $v$-small filtered category. If $F$ is an $I$-diagram of presheaves of $v$-small types on $C$ and every $F(i)$ is an ind-object, then the presheaf $\operatorname{colim}_I F$ is an ind-object.

## Idea

Think of finite subsets ordered by inclusion: a filtered union of sets that are themselves filtered unions need not be treated as a new kind of object. Here representable presheaves play the role of the building blocks, without requiring the transition maps to be inclusions.

## Statements

- [Closure under small filtered colimits](closure-under-small-filtered-colimits.md) — `CategoryTheory.Limits.isIndObject_colimit`.
