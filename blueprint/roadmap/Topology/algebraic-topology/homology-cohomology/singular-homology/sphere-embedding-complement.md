# What a sphere embedding tells us about its complement

Let $R$ be a commutative ring with unit. A topological embedding $D^k\hookrightarrow S^n$, $0\le k\le n$, has open, nonempty complement with zero reduced singular homology over $R$. If $B\subset S^n$ is the image of an embedding of $S^k$, $0\le k<n$, then

$$
\widetilde H_j(S^n\setminus B;R)\cong
\begin{cases} R & j=n-k-1,\\0&j\ne n-k-1\end{cases}\qquad (j\ge0).
$$

Here $H_j(-;R)$ is singular homology with coefficients in the $R$-module $R$. For reduced homology we augment the singular chains in degree $-1$ by $R$, with $\epsilon:C_0(X;R)\to R$ sending each point to $1$. Thus reduced zero-cycles have total coefficient zero. Neither embedding has to be smooth or locally flat. The formula gives an isomorphism of modules, not a preferred sign for a generator, a retraction onto a standard sphere, or the fundamental group of the complement.

**Why passing to smaller embedded boxes works.** Suppose $X$ is Hausdorff and $(X_i)$ is a nonempty directed family of subspaces under inclusion. Assume every compact subset of $X$ lies in a single $X_i$. For every $j\ge0$, the maps induced by inclusion give an isomorphism $\varinjlim_i H_j(X_i;R)\longrightarrow H_j(X;R)$. A singular chain uses finitely many maps from compact simplices; the union of their images is compact. Thus a cycle in $X$ already occurs in one stage. If a cycle at stage $i$ becomes a boundary in $X$, capture its bounding chain at a stage $h$ and take a common upper bound for $i,h$. There the cycle is a boundary. This is precisely the zero test in the direct limit, not an assertion that the transition maps on homology are injective. The same argument works for augmented zero-cycles. A family of increasing open sets with union $X$ satisfies the compact-capture condition.

**Using Mayer–Vietoris in reduced degree zero.** For an ordered open cover $U,V$ of $Y$, the [ordinary Mayer–Vietoris sequence](../mayer-vietoris.md) comes from the short exact sequence of the intersection chains, the direct sum of the chains on the two opens, and the small chains of $Y$. The first map is inclusion in the first summand and minus inclusion in the second; the next adds the two chains. Augment all three complexes: the additional row in degree $-1$ is

$$
0\longrightarrow R\xrightarrow{\,r\mapsto(r,-r)\,} R\oplus R\xrightarrow{\,(a,b)\mapsto a+b\,} R\longrightarrow 0.
$$

In this row the kernel of addition consists precisely of the signed diagonal pairs. The row commutes with the degree-zero augmentations because inclusions preserve the sum of coefficients. Small chains contain every point; their inclusion computes ordinary homology and is the identity in degree $-1$, hence computes reduced homology as well. The long exact sequence of these augmented complexes is therefore the reduced Mayer–Vietoris sequence, including the term $\widetilde H_0(U\cap V;R)$ used below.

**The ball.** Use a parametrisation by the closed cube. For $k=0$ the complement is Euclidean space. For $k>0$, cut the cube in half perpendicular to the first coordinate. Denote the two closed images by $P,Q$ and their common face by $F$. The open sets $S^n\setminus P,S^n\setminus Q$ cover $S^n\setminus F$ and intersect in the complement of the whole cube. By induction the face complement has zero reduced homology. Reduced Mayer–Vietoris therefore injects each reduced homology group of the whole-cube complement into the sum of the groups for the two half-cube complements. These complements are nonempty: an embedded closed cube cannot be all of $S^n$, since a cube is contractible and $S^n$ has nonzero reduced integral homology in degree $n$ by [the homology of spheres](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=129).

If a class were nonzero, it would remain nonzero for at least one half. Repeat in that half, always bisecting **the same coordinate**. The nested boxes intersect in a single slice homeomorphic to $D^{k-1}$; their open complements exhaust the complement of that slice. Compact capture now says that the class surviving at every chosen stage survives in the slice complement. This contradicts the induction hypothesis. The argument applies also in reduced degree zero; in particular with integral coefficients the ball complement is path-connected. Acyclic does not mean contractible.

**The sphere.** For $k=0$ the two deleted points leave a space homotopy equivalent to $S^{n-1}$ (remove one, then retract punctured Euclidean space radially). For $k>0$, write the embedded sphere as the union of the images of its closed hemispheres, with common equator $E$. Their open complements cover $S^n\setminus E$, and both are acyclic by the ball calculation. The reduced connecting map gives $\widetilde H_{j+1}(S^n\setminus E;R)\cong\widetilde H_j(S^n\setminus B;R)$ for $j\ge0$. Induction gives the formula. The complement is open by compactness of $B$ and nonempty since $S^k$ and $S^n$ have distinct integral homology for $k<n$. In codimension one ordinary $H_0=R\oplus R$; in higher codimension $H_0=R$. These formulas hold also for the zero ring. To count components we use integral coefficients.

**Separation, including the frontier.** For $n\ge1$ let $k=n-1$. Ordinary integral $H_0$ is [free on the path components](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SingularHomology/HomologyZero.lean#L35 "TopCat.singularHomology₀Iso"); its rank here is two, so the complement has exactly two path components. It is open in a locally path-connected sphere; these are also its connected components and are open. Each frontier is contained in $B$. For the reverse inclusion, take any $x\in B$ and any open neighbourhood $W$ of $x$. Choose a small relative open cap about $x$ in $B\cap W$ whose complement in $B$ is a closed $(n-1)$-ball (a singleton when $n=1$). Removing just that closed ball leaves a path-connected space. Join points of the two components by a path there. Its first and last encounters with the closed set $B$ must lie in the cap; approaching those encounters from the two ends gives points of both components in $W$. Thus $B$ is the frontier of **each** component. This does not make their closures balls. In particular a knot in $S^3$ has $H_0=H_1=R$ and no higher homology, without implying that it is unknotted.

## Depends on

- [Singular homology with coefficients](../singular-homology-functor.md): use the coefficient module $R$ for both the ball and the sphere complement; specialise to the integers to count path components.
- [The singular chain complex](../singular-chain-complex-functor.md): its degree-zero augmentation specifies the reduced groups in the statement.

## Proof depends on

- [The singular homology Mayer–Vietoris sequence](../mayer-vietoris.md): its signed open-cover chain sequence, augmented as above, gives the half-cube injection and the hemisphere connecting isomorphism.

## Expansion

Isolate the compact-capture lemma, including eventual vanishing of a class represented at a specified stage. In the bisection argument this identifies precisely why a class surviving on every chosen half would survive on their limiting slice.

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=130), ENS M1, 2009–10, §5.3, Proposition 5.22 through Theorem 5.26, printed pp.130–135.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=178), §2.B, Proposition 2B.1.
