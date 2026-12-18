# A tensor test for internal projectivity: statement

Let $R$ be a commutative ring and $P$ a light condensed $R$-module. For a light profinite space $S$, write $R[S]$ for the free module on its associated light condensed set. Then $P$ is internally projective if and only if for every epimorphism $e:A\to B$, space $S$ and map $g:P\otimes R[S]\to B$, there are a surjection of light profinite spaces $p:T\to S$ and a map $h:P\otimes R[T]\to A$ satisfying $e\circ h=g\circ(1_P\otimes R[p])$.

Source: Mathlib, [`LightCondensed.internallyProjective_iff_tensor_condition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/InternallyProjective.lean#L102 "LightCondensed.internallyProjective_iff_tensor_condition").
