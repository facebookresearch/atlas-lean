# Functors preserving monomorphisms

Let $F:C\to D$ be a functor. A monomorphism is an arrow $m$ for which $m\circ g=m\circ h$ implies $g=h$ for parallel arrows into its source. The functor preserves monomorphisms if $F(m)$ is a monomorphism in $D$ for every monomorphism $m$ in $C$.

Source: Mathlib, [`CategoryTheory.Functor.PreservesMonomorphisms`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/EpiMono.lean#L33 "CategoryTheory.Functor.PreservesMonomorphisms").
