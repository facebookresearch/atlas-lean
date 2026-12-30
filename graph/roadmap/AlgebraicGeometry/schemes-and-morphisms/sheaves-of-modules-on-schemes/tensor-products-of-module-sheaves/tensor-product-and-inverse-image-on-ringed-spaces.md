# Tensor product and inverse image of sheaves of modules on ringed spaces

Let $(X,\mathcal O_X)$ be a [ringed space](../../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/ringed-space.md), and let $\operatorname{Mod}(\mathcal O_X)$ be the category of the [sheaves of $\mathcal O_X$-modules](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/sheaves-of-modules-over-a-ring-sheaf/statement.md) on $X$.

- The *tensor product* $\mathcal F\otimes\mathcal G=\mathcal F\otimes_{\mathcal O_X}\mathcal G$ is the sheaf associated with the presheaf $U\mapsto\mathcal F(U)\otimes_{\mathcal O_X(U)}\mathcal G(U)$.
- A sheaf $\mathcal E$ in $\operatorname{Mod}(\mathcal O_X)$ is *locally free of finite rank* if every point of $X$ has an open neighbourhood $U$ with $\mathcal E|_U\cong\mathcal O_U^{\,n}$ for some integer $n\ge0$, which may depend on the point.
- A *morphism of ringed spaces* $f:X'\to X$ is a continuous map with a homomorphism $\mathcal O_X\to f_*\mathcal O_{X'}$ of sheaves of rings. For $\mathcal F$ in $\operatorname{Mod}(\mathcal O_{X'})$ the [direct image](../../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/the-direct-image-functor-on-sheaves.md) $f_*\mathcal F$ is a sheaf of $\mathcal O_X$-modules through this homomorphism.
- For $\mathcal G$ in $\operatorname{Mod}(\mathcal O_X)$ the *inverse image* is $f^*\mathcal G=f^{-1}\mathcal G\otimes_{f^{-1}\mathcal O_X}\mathcal O_{X'}$, where $f^{-1}$ is the inverse image of sheaves of abelian groups.

These functors have the following properties.

1. $f^*$ is left adjoint to $f_*$.
2. The tensor product is associative and commutative up to natural isomorphisms. There are natural isomorphisms $\mathcal F\otimes\mathcal O_X\cong\mathcal F$, $f^*\mathcal O_X\cong\mathcal O_{X'}$ and $f^*(\mathcal F\otimes\mathcal G)\cong f^*\mathcal F\otimes f^*\mathcal G$. The tensor product is an additive functor of each of its two arguments when the other one is fixed, and $f^*$ and $f_*$ are additive functors.
3. All constructions commute with the restriction to open sets. For $V\subseteq X$ open and the restriction $f_V:f^{-1}(V)\to V$ of $f$ we have $(f_*\mathcal F)|_V=(f_V)_*(\mathcal F|_{f^{-1}(V)})$ and $(f^*\mathcal G)|_{f^{-1}(V)}\cong f_V^*(\mathcal G|_V)$.
4. If $\mathcal E$ is locally free of finite rank on $X$, then $f^*\mathcal E$ is locally free of finite rank on $X'$.
5. The stalks are $(\mathcal F\otimes\mathcal G)_x\cong\mathcal F_x\otimes_{\mathcal O_{X,x}}\mathcal G_x$ for $x\in X$ and $(f^*\mathcal G)_{x'}\cong\mathcal G_{f(x')}\otimes_{\mathcal O_{X,f(x')}}\mathcal O_{X',x'}$ for $x'\in X'$, by natural isomorphisms that send the germ of $s\otimes t$ to the tensor product of the germs of $s$ and $t$.

## Depends on

- [A ringed space](../../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/ringed-space.md)
- [Sheaves of modules over a ring sheaf](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/sheaves-of-modules-over-a-ring-sheaf/statement.md)
- [The direct image functor on sheaves](../../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/the-direct-image-functor-on-sheaves.md)

## Proof depends on

- [Inverse image is left adjoint to direct image](../../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/inverse-image-is-left-adjoint-to-direct-image.md), for item 1
- [The stalk of a presheaf at a point](../../../../Topology/sheaves-on-spaces/stalks-and-points-of-a-topological-site/the-stalk-of-a-presheaf-at-a-point.md) and [Sheafification keeps the stalks](../../../../Topology/sheaves-on-spaces/sheafification-on-topological-spaces/sheafification-keeps-the-stalks.md), for item 5
- The stalk of $f^{-1}\mathcal G$ at $x'$ is the stalk of $\mathcal G$ at $f(x')$ (`TopCat.Presheaf.stalkPullbackIso` in Mathlib), for item 5
- [Exactness of a complex of sheaves can be read off on stalks](../../../../Topology/sheaves-on-spaces/sheaves-of-abelian-groups-and-stalkwise-exactnes/exactness-of-a-complex-of-sheaves-can-be-read-of.md), for the isomorphisms in item 2, which are checked on the stalks in item 5

## Expansion

- Source check: compare the definitions and the five items with the sources below.
- A good expansion links the scheme case to the pages of this folder on the monoidal structure and on the pullback of tensor products.

## Sources

- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Chapter II, Section 5, for the definitions and the adjunction.
