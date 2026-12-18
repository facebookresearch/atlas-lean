# Smooth presentation through a finite-type point

Let $S$ be a locally Noetherian scheme, and let $F : (\mathrm{Sch}/S)_{\mathrm{fppf}}^{\mathrm{opp}} \to \mathrm{Set}$ be a [functor](../../../CategoryTheory/categories-and-functors/functor.md) on the big [fppf](../../grothendieck-topologies/fppf-topology-on-schemes.md) site whose diagonal is representable by [algebraic spaces](algebraic-space-fppf-sheaf-definition.md). Let $k$ be a finite-type field over $S$, let $x_0 \in F(\operatorname{Spec}(k))$, and let $s \in S$ be the image of $\operatorname{Spec}(k) \to S$. Assume that $\mathcal{O}_{S,s}$ is a G-ring and that $F$ satisfies the following five conditions:

1. $F$ is limit preserving: for every directed inverse system of affine $S$-schemes with limit $T = \varprojlim_i T_i$, the canonical map $\varinjlim_i F(T_i) \to F(T)$ is [bijective](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md).
2. $F$ satisfies the Rim–Schlessinger condition: for every pushout $Y \amalg_X X'$ in which $X \to X'$ is a closed immersion and $Y$, $X$, $X'$ and $Y \amalg_X X'$ are spectra of [Artinian](../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md) [local](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) rings of finite type over $S$, the map $F(Y \amalg_X X') \to F(Y) \times_{F(X)} F(X')$ is bijective.
3. For every finite-type field $K$ over $S$ and every $a \in F(\operatorname{Spec}(K))$, the tangent space $TF_{K,a}$ is finite dimensional over $K$.
4. Every formal object is effective. A formal object $\xi = (R,\xi_n)$ consists of a [Noetherian](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) complete local $S$-algebra $R$, with [maximal ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md) $\mathfrak m$ and [residue field](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) of finite type over $S$, and elements $\xi_n \in F(\operatorname{Spec}(R/\mathfrak m^n))$ for $n \ge 1$ satisfying $\xi_{n+1}|_{\operatorname{Spec}(R/\mathfrak m^n)} = \xi_n$. Effectiveness means that there exists $z \in F(\operatorname{Spec}(R))$ with $\xi_n = z|_{\operatorname{Spec}(R/\mathfrak m^n)}$ for all $n \ge 1$.
5. $F$ satisfies openness of versality: if $W$ is locally of finite type over $S$, $z \in F(W)$, and $w_0 \in W$ is a finite-type point at which $z$ is versal, then there exists an open neighbourhood $w_0 \in W' \subset W$ at every finite-type point of which $z$ is versal. Here $z$ is versal at $w_0$ when the formal object given by $\mathcal{O}_{W,w_0}^{\wedge}$ and the restrictions of $z$ to $\operatorname{Spec}(\mathcal{O}_{W,w_0}/\mathfrak m_{w_0}^n)$ is versal.

There exist a scheme $U$ with a morphism of finite type $U \to S$, an element $x \in F(U)$ inducing a smooth morphism $x : U \to F$, and a finite-type point $u_0 \in U$ whose residue field is $k$, such that $x|_{\operatorname{Spec}(k)} = x_0$.

## Expansion

- Define a scheme $X$ to be locally Noetherian when every $x\in X$ has an affine open neighbourhood $\operatorname{Spec}(R)$ with $R$ Noetherian (The Stacks Project, Properties, Definition 01OV).
- Define a point $s$ of a scheme $S$ to be a finite type point when the canonical morphism $\operatorname{Spec}(\kappa(s))\to S$ is of finite type (The Stacks Project, Morphisms, Definition 02J1).
- Define a field of finite type over $S$ as a field $k$ with a morphism $\operatorname{Spec}(k)\to S$ of finite type (The Stacks Project, Artin's Axioms, Section 07T2).
- Define a ring $R$ to be a G-ring when $R$ is Noetherian and for every [prime ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md) $\mathfrak p$ of $R$ the ring map $R_{\mathfrak p}\to(R_{\mathfrak p})^\wedge$ to the completion is regular (The Stacks Project, More on Algebra, Definition 07GH).
- Define, for a field $K$ of finite type over $S$ and $a\in F(\operatorname{Spec}(K))$, the predeformation functor $F_{K,a}(A)=\{x\in F(\operatorname{Spec}(A)):x|_{\operatorname{Spec}(K)}=a\}$ on Artinian local $\Lambda$-algebras $A$ with residue field $K$, and its tangent space $TF_{K,a}=F_{K,a}(K[\epsilon])$ (The Stacks Project, Artin's Axioms, Section 07XZ, with Formal Deformation Theory, Definition 06IG).
- Define a formal object $\xi$ of a category $\mathcal F$ cofibred in [groupoids](../../../CategoryTheory/examples-of-categories/groupoid.md) over $\mathcal C_\Lambda$, lying over $R$, to be versal when the induced morphism $\underline R|_{\mathcal C_\Lambda}\to\mathcal F$ is smooth, and call $z$ versal at a finite type point when the formal object it induces in the associated predeformation category is versal (The Stacks Project, Formal Deformation Theory, Definition 06HR, and Artin's Axioms, Section 07XZ).
- Define a transformation $a:F\to G$ of functors on $(\mathit{Sch}/S)_{fppf}$ that is representable by algebraic spaces to be smooth when for every scheme $U$ and every $y\in G(U)$ the morphism of algebraic spaces $F\times_{G,y}U\to U$ is smooth (The Stacks Project, Algebraic Stacks, Definition 03YK).
- Define a morphism of algebraic spaces $f:X\to Y$ to be smooth when there are a scheme $V$ with a surjective [étale morphism](../../schemes-and-morphisms/etale-morphism-of-schemes.md) $V\to Y$ and a scheme $U$ with a surjective étale morphism $U\to X\times_YV$ such that the composite $U\to V$ is a [smooth morphism of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) (The Stacks Project, Morphisms of Spaces, Definition 03ZC).
- Define a transformation $a:F\to G$ of functors on $(\mathit{Sch}/S)_{fppf}$ to be representable by algebraic spaces when for every scheme $U$ and every $y\in G(U)$ the fibre product $F\times_{G,y}U$ is representable by an algebraic space over $U$ (The Stacks Project, Algebraic Stacks, Definition 02ZW).
- Define the spectrum $\operatorname{Spec}(R)$ of a ring $R$ as the set of [prime ideals](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md) of $R$, with the topology whose [closed sets](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) are the sets $V(T)$ of primes containing a subset $T\subseteq R$ (The Stacks Project, Algebra, Definition 00DZ).
- Define a predeformation category as a category $\mathcal F$ cofibred in groupoids over $\mathcal C_\Lambda$ such that $\mathcal F(k)$ contains at least one object and has a unique morphism between any two objects (The Stacks Project, Formal Deformation Theory, Definition 06GS).
- Define condition (S1) on a category $\mathcal F$ cofibred in groupoids over $\mathcal C_\Lambda$: every pair of morphisms $x_1\to x\leftarrow x_2$ in $\mathcal F$ lying over $A_1\to A\leftarrow A_2$ with $A_2\to A$ surjective completes to a commutative square with an object $y$ over $A_1\times_AA_2$ (The Stacks Project, Formal Deformation Theory, Definition 06HW).
- Define condition (S2): (S1) holds for diagrams over $A\to k\leftarrow k[\epsilon]$, and any two such completions $y,y'$ over $A\times_kk[\epsilon]$ of the same diagram are related by a morphism $y\to y'$ over the identity compatible with the maps to $x$ (The Stacks Project, Formal Deformation Theory, Definition 06HW).
- Define a morphism $\varphi:\mathcal F\to\mathcal G$ of categories cofibred in groupoids over $\mathcal C_\Lambda$ to be smooth when for every surjection $B\to A$ in $\mathcal C_\Lambda$, every $x\in\mathcal F(A)$, $y\in\mathcal G(B)$ and morphism $y\to\varphi(x)$ over $B\to A$, there are $x'\in\mathcal F(B)$, a morphism $x'\to x$ over $B\to A$ and a morphism $\varphi(x')\to y$ over $\mathrm{id}_B$ whose composite with $y\to\varphi(x)$ is $\varphi(x'\to x)$ (The Stacks Project, Formal Deformation Theory, Definition 06HG).
- Prove that if $F$ satisfies the Rim–Schlessinger condition, then its predeformation category at $(k, x_0)$ satisfies (S1) and (S2) (The Stacks project authors, 2026, Tag 07WU and Remark 07WV).
- Prove that a predeformation category satisfying (S1) and (S2) with finite-dimensional tangent space has a versal formal object (The Stacks project authors, 2026, Tag 06IW).
- Prove that if $\mathcal O_{S,s}$ is a G-ring and $F$ is limit preserving, then a versal effective formal object whose first term lies over $\operatorname{Spec}(k) \to S$ with image $s$ yields a morphism of finite type $U \to S$, a finite-type point $u_0 \in U$ with residue field $k$ and an element of $F(U)$ versal at $u_0$ (The Stacks project authors, 2026, Tag 07XH).
- Prove that if $U$ is locally of finite type over $S$, $x \in F(U)$ is versal at every finite-type point of $U$ and $F$ satisfies the Rim–Schlessinger condition, then for every field $k'$ of finite type over $S$ and every $u \in U(\operatorname{Spec}(k'))$ the induced map of predeformation categories is smooth (The Stacks project authors, 2026, Tag 07XT).
- Prove that a transformation $f : G \to F$ representable by algebraic spaces that induces smooth maps of predeformation categories at every field of finite type over $S$, with $G$ and $F$ limit preserving, is smooth (The Stacks project authors, 2026, Tag 07XX).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)
- [Maximal ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [Artinian ring](../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)
- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Proof depends on

- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Groupoid](../../../CategoryTheory/examples-of-categories/groupoid.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Artin's Axioms, Lemma ([Tag 07XY](https://stacks.math.columbia.edu/tag/07XY)), Section ([Tag 07XZ](https://stacks.math.columbia.edu/tag/07XZ)), and the functor application in the proof of Proposition 98.17.1 ([Tag 07Y1](https://stacks.math.columbia.edu/tag/07Y1)).
