# Lax, strong and oplax monoidal structures on an enriched functor

Let $V$ be symmetric monoidal with tensor $\odot$ and unit $I$. Let $C$ and $D$ be monoidal $V$-categories. Thus for $X=C,D$ the tensor is a $V$-functor $X\boxtimes X\to X$ on the enriched tensor product, with unit object $I_X$. The associator $\alpha^X$ (from left to right bracketing) and the left and right unitors $\lambda^X,\rho^X$ (removing the unit) are $V$-natural isomorphisms satisfying the pentagon and triangle laws. Write $\otimes$ for the tensor in either category and $1$ for an identity arrow. An arrow $x\to y$ in the underlying category of $X$ is a map $I\to X(x,y)$ in $V$.

Fix a $V$-functor $F:C\to D$, with maps $F_{a,a'}:C(a,a')\to D(Fa,Fa')$ preserving identities and composition. Compare the $V$-functors $P,Q:C\boxtimes C\to D$ given by

$$
P(a,b)=Fa\otimes Fb,\qquad Q(a,b)=F(a\otimes b).
$$

On hom-objects, $P$ applies $F_{a,a'}\odot F_{b,b'}$ followed by the tensor of $D$, while $Q$ applies the tensor of $C$ followed by $F_{a\otimes b,a'\otimes b'}$.

For either direction $t:R\Rightarrow S$ between $P$ and $Q$, **enriched naturality** requires, for every $x=(a,b)$ and $y=(a',b')$, equality of the following maps in $V$:

$$
(t_y)_*\circ R_{x,y}=(t_x)^*\circ S_{x,y}:
C(a,a')\odot C(b,b')\longrightarrow D(Rx,Sy).
$$

Here $R_{x,y},S_{x,y}$ are the maps on hom-objects, $(t_y)_*$ is postcomposition by $t_y$ and $(t_x)^*$ is precomposition by $t_x$.

A **lax monoidal** structure on $F$ consists of $u:I_D\to F(I_C)$ and a $V$-natural $\mu:P\Rightarrow Q$. For all objects $a,b,c$ of $C$ the equations are

$$
\begin{aligned}
F(\alpha^C_{a,b,c})\circ\mu_{a\otimes b,c}\circ(\mu_{a,b}\otimes 1)
  &=\mu_{a,b\otimes c}\circ(1\otimes\mu_{b,c})\circ\alpha^D_{Fa,Fb,Fc},\\
F(\lambda^C_a)\circ\mu_{I_C,a}\circ(u\otimes 1)&=\lambda^D_{Fa},\\
F(\rho^C_a)\circ\mu_{a,I_C}\circ(1\otimes u)&=\rho^D_{Fa}.
\end{aligned}
$$

The structure is **strong monoidal** when $u$ and every $\mu_{a,b}$ are invertible.

An **oplax monoidal** structure consists of $v:F(I_C)\to I_D$ and a $V$-natural $\delta:Q\Rightarrow P$. For all $a,b,c$ the equations are

$$
\begin{aligned}
\alpha^D_{Fa,Fb,Fc}\circ(\delta_{a,b}\otimes 1)\circ\delta_{a\otimes b,c}
  &=(1\otimes\delta_{b,c})\circ\delta_{a,b\otimes c}\circ F(\alpha^C_{a,b,c}),\\
(v\otimes 1)\circ\delta_{I_C,a}\circ F((\lambda^C_a)^{-1})&=(\lambda^D_{Fa})^{-1},\\
(1\otimes v)\circ\delta_{a,I_C}\circ F((\rho^C_a)^{-1})&=(\rho^D_{Fa})^{-1}.
\end{aligned}
$$

## Depends on

- [Monoidal structures on categories](../../monoidal-categories/monoidal-structures-on-categories/statement.md) — the associator, unitors and their coherence laws.
- [Braiding a monoidal category](../../monoidal-categories/braided-and-symmetric-monoidal-categories/braiding-a-monoidal-category/statement.md) — the braiding of the base.
- [Categories enriched in a monoidal category](../categories-enriched-in-a-monoidal-category/statement.md) — hom-objects, identities and enriched composition.
- [Enriched categories and full functor mapping objects](enriched-functor-mapping.md) — enriched functors and their ordinary compatibility.
- [Hom-objects of the enriched tensor product](../enriched-tensor-product/e-hom-tensor-eq.md) — the joint hom-object for a pair of arguments.
- [Identities of the enriched tensor product](../enriched-tensor-product/e-id-tensor-eq.md) — identities on pairs.
- [Composition in the enriched tensor product](../enriched-tensor-product/e-comp-tensor-eq.md) — composition on pairs.
- [Unit-graded natural transformations](../enriched-natural-transformations-and-yoneda/enriched-natural-transformation/unit-graded-nat-trans.md) — naturality on hom-objects.
- [Lax monoidal structures on functors](../../monoidal-categories/monoidal-functors-and-transport/lax-monoidal-structures-on-functors/statement.md) — the underlying lax comparisons and coherence laws.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `CategoryTheory.EnrichedFunctor` and `CategoryTheory.GradedNatTrans` in `Mathlib.CategoryTheory.Enriched.Basic` for the enriched functor and unit-graded naturality conventions; `CategoryTheory.Functor.LaxMonoidal`, `CategoryTheory.Functor.Monoidal` and `CategoryTheory.Functor.OplaxMonoidal` in `Mathlib.CategoryTheory.Monoidal.Functor` for the ordinary comparison directions and coherence laws.
