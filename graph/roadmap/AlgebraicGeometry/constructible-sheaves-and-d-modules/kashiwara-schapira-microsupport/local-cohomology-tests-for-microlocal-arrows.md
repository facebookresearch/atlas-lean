# Local cohomology tests for microlocal arrows

Let $X$ be a smooth real manifold, $\mathbf{k}$ a commutative ring with identity and finite global dimension, and $\Omega\subseteq T^*X$ any subset. Write $D=D^b(\mathbf{k}_X)$ for the bounded derived category of sheaves of $\mathbf{k}$-modules on $X$.

For $x\in X$ and a smooth real function $\varphi$ on an open neighborhood $V$ of $x$, put

$$
T_{x,\varphi}(F)=\bigl(R\Gamma_{\{y\in V:\varphi(y)\ge\varphi(x)\}}(F|_V)\bigr)_x.
$$

For an arrow $u:F\to G$ of $D$ the following are equivalent:

- Some distinguished triangle $F\xrightarrow{u}G\to H\to F[1]$ has $\operatorname{SS}(H)\cap\Omega=\varnothing$.
- There is an open $U\subseteq T^*X$ containing $\Omega$ such that $T_{x,\varphi}(u)$ is an isomorphism for every test with $(x,d\varphi(x))\in U$.

In the first condition one can replace some triangle by every triangle beginning with $u$. These arrows satisfy two out of three: for composable $u,v$, if two of $u,v,v\circ u$ satisfy the conditions then the third does too.

## Depends on

- [Global dimension of a ring](../../../RingTheory/syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md)
- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [The pretriangulated axioms](../../../CategoryTheory/triangulated-categories/pretriangulated-structures/the-pretriangulated-axioms.md)

## Proof depends on

- [Preservation of distinguished triangles](../../../CategoryTheory/triangulated-categories/triangulated-functors/preservation-of-distinguished-triangles.md)
- [Exactness after applying a homological functor](../../../CategoryTheory/triangulated-categories/homological-functors/exactness-after-applying-a-homological-functor.md)

## Expansion

Construct the local cohomology test functors as triangulated functors $D^b(\mathbf{k}_X)\to D^b(\mathbf{k})$.

## Sources

Derived here from the local cohomology tests for microsupport. For the localization, see Stéphane Guillermou and Pierre Schapira, *Microlocal theory of sheaves and Tamarkin’s non displaceability theorem*, arXiv:1106.1576v2, §1, Localization, pp. 14–15.
