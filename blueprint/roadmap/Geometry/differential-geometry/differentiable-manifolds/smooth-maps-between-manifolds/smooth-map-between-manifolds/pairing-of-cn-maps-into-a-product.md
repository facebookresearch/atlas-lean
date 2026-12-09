# Pairing of C^n maps into a product

Let $𝕜$ be a nontrivially normed field and $n$ a natural number, $\infty$ or $\omega$. Let $M$, $M'$ and $N'$ be charted spaces modelled on topological spaces $H$, $H'$ and $G'$, with models with corners $I$, $I'$ and $J'$ embedding these into normed spaces $E$, $E'$ and $F'$ over $𝕜$. If $f:M\to M'$ is of class $C^n$ for the models $I$ and $I'$, and $g:M\to N'$ is of class $C^n$ for $I$ and $J'$, then the map $x\mapsto(f(x),g(x))$ from $M$ to $M'\times N'$ is of class $C^n$ for the model $I$ on $M$ and the product model $I'\times J'$ on $M'\times N'$.

Here $M'\times N'$ is charted over $H'\times G'$, with charts the products of charts, and $I'\times J'$ embeds $H'\times G'$ into $E'\times F'$.

## Sources

- Mathlib, [`ContMDiff.prodMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Constructions.lean#L84 "ContMDiff.prodMk").
