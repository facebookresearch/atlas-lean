# Comparing a mapped equalizer with an equalizer

Let $f,g:X\to Y$ be parallel arrows in $C$ and $G:C\to D$ a functor. An equalizer of $f,g$ is universal among arrows $e$ to $X$ with $f\circ e=g\circ e$. If the equalizers of $f,g$ and of $G(f),G(g)$ exist and $G$ preserves the limit of the parallel-pair diagram, there is a canonical isomorphism $G(\operatorname{eq}(f,g))\cong\operatorname{eq}(G(f),G(g))$.

Source: Mathlib, [`CategoryTheory.Limits.PreservesEqualizer.iso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Equalizers.lean#L91 "CategoryTheory.Limits.PreservesEqualizer.iso").
