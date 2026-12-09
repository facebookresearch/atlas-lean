# Definition of a model with corners

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb{k}$ and $H$ a topological space. A model with corners $I$ on $E$ with model space $H$ consists of a map $I:H\to E$, a map $I^{-1}:E\to H$ and a set $T\subseteq E$, its target, such that:

1. $I(h)\in T$ and $I^{-1}(I(h))=h$ for every $h\in H$;
2. $I(I^{-1}(y))=y$ for every $y\in T$;
3. $I$ is continuous on $H$ and $I^{-1}$ is continuous on all of $E$;
4. the range $I(H)$ has nonempty interior in $E$;
5. if $\mathbb{k}$ is real or complex, in the sense that its normed-field structure is the one induced by some real-or-complex scalar field structure on $\mathbb{k}$ (as for $\mathbb{R}$ and $\mathbb{C}$), then $I(H)$ is convex in $E$ regarded as a real vector space by restriction of scalars; for any other nontrivially normed field $\mathbb{k}$, $I(H)=E$.

## Sources

- Mathlib, [`ModelWithCorners`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L164 "ModelWithCorners").
