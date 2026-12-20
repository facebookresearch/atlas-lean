# Effective presentations along a functor: definition

For a functor $F:C\to D$, an effective presentation of $X$ in $D$ consists of an object $p$ in $C$ and an effective epimorphism $F(p)\to X$. Effective means that any map out of the source that agrees on every pair identified by this epimorphism descends uniquely to a map out of $X$.

Source: Mathlib, [`CategoryTheory.Functor.EffectivePresentation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EffectiveEpi/Enough.lean#L29 "CategoryTheory.Functor.EffectivePresentation").
