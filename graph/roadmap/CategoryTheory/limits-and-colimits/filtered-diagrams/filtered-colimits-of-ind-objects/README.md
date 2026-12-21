# Filtered colimits of ind-objects

Let $C$ have morphisms in universe $v$. An ind-object here is a presheaf of $v$-small types on $C$ that admits a presentation as a $v$-small filtered colimit of representable presheaves $\operatorname{Hom}_C(-,c)$. Let $F$ be a diagram of such presheaves indexed by a $v$-small filtered category $I$. If every $F(i)$ is an ind-object, their colimit as presheaves is an ind-object.

## Idea

Think of finite subsets ordered by inclusion: a filtered union of sets that are themselves filtered unions need not be treated as a new kind of object. Here representable presheaves play the role of the building blocks, without requiring the transition maps to be inclusions.

## Statements

- [Closure under small filtered colimits](closure-under-small-filtered-colimits.md) — `CategoryTheory.Limits.isIndObject_colimit`.
