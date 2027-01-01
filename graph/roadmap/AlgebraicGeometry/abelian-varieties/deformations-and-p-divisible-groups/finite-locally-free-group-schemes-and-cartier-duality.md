# Finite locally free group schemes and Cartier duality

This node is still to be broken down: the statements are precise, but their proofs are not.

Let $S$ be a scheme. A finite locally free group scheme over $S$ is a group scheme $G \to S$ whose
structure morphism is finite and locally free; its rank, the rank of the locally free
$\mathcal{O}_S$-module of its functions, is a locally constant function on $S$. A sequence $0 \to G'
\to G \to G'' \to 0$ of commutative finite locally free group schemes over $S$ is exact if it is
exact as a sequence of fppf sheaves. The targets are:

1. (Quotients and ranks.) Let $G$ be a commutative finite locally free group scheme over $S$ and $H
   \subset G$ a closed subgroup scheme that is finite locally free over $S$. The fppf quotient $G/H$
   is represented by a finite locally free group scheme, $G \to G/H$ is faithfully flat, and
   $\operatorname{rk} G = \operatorname{rk} H \cdot \operatorname{rk}(G/H)$. Consequently, if $f
   \colon G \to G''$ is a homomorphism of commutative finite locally free group schemes whose kernel
   $K$ is finite locally free with $\operatorname{rk} G = \operatorname{rk} K \cdot
   \operatorname{rk} G''$, then $f$ is an epimorphism of fppf sheaves and induces $G/K \cong G''$.
2. (Cartier duality.) For a commutative finite locally free group scheme $G$ over $S$, the fppf
   sheaf $G^D = \underline{\operatorname{Hom}}(G, \mathbb{G}_m)$ is represented by a commutative
   finite locally free group scheme of the same rank, whose functions are the $\mathcal{O}_S$-dual
   of those of $G$; the canonical map $G \to (G^D)^D$ is an isomorphism; and $G \mapsto G^D$ takes
   an exact sequence $0 \to G' \to G \to G'' \to 0$ to an exact sequence $0 \to G''^D \to G^D \to
   G'^D \to 0$.
3. (Line bundles on quotients.) Let $G$ be a commutative finite locally free group scheme over $S$
   acting freely on an $S$-scheme $X$ with structure morphism $\pi \colon X \to S$, such that the
   fppf quotient $p \colon X \to Y = X / G$ is a scheme and $(\pi_T)_* \mathcal{O}_{X_T} =
   \mathcal{O}_T$ for every $S$-scheme $T$. Then for every $S$-scheme $T$ there is a canonical
   isomorphism, compatible with base change in $T$, from the group of isomorphism classes of line
   bundles $L$ on $Y_T$ with $p_T^* L \cong \mathcal{O}_{X_T}$ to $G^D(T)$; it sends $L$ to the
   character by which $G$ acts on a trivialization of $p_T^* L$.

The page on [p-divisible groups](p-divisible-group.md) uses them as follows. For a $p$-divisible
group $(G_i)$ of height $h$, multiplication by $p^s$ on $G_{j+s}$ has kernel $G_{j+s}[p^s] = G_s$
and image in $G_{j+s}[p^j] = G_j$, and $\operatorname{rk} G_{j+s} = \operatorname{rk} G_s \cdot
\operatorname{rk} G_j$, so item 1 makes it an epimorphism $G_{j+s} \to G_j$ and gives the exact
sequences $0 \to G_s \to G_{j+s} \to G_j \to 0$ (Chai–Oort, (1.18)); item 2 dualizes them into the
exact sequences that define the Serre dual (Chai–Oort, (1.20)). These arguments hold for every
$p$-divisible group, for instance $\mu_{p^\infty}$, of height $1$, which is not the $p$-divisible
group of an abelian scheme. The pages on the [dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md) and
the [dual abelian scheme](../abelian-schemes/dual-abelian-scheme.md) use 3 with $X = A$, $G = \operatorname{Ker}(f)$
and $Y = B$ for an isogeny $f \colon A \to B$, which is faithfully flat with $A \times_B A \cong A
\times_S \operatorname{Ker}(f)$, so that $B$ is the quotient, to identify the kernel of the dual
isogeny with $\operatorname{Ker}(f)^D$ (van der Geer–Moonen, Theorem (7.5)).

## Depends on

- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md), for the
  fppf sheaves of the statement
- [The topology induced on an over category](../../../CategoryTheory/sites-and-sheaves/functors-of-sites-and-pullback/topology-on-an-over-category.md),
  for the fppf site of schemes over $S$
- [The sheaf of morphisms between two sheaves](../../../CategoryTheory/sites-and-sheaves/sheaf-of-morphisms-of-sheaves.md),
  for the sheaf $\underline{\operatorname{Hom}}(G, \mathbb{G}_m)$, taken between sheaves of groups
  so that its sections are homomorphisms
- [The abelian structure on a category of sheaves](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md),
  for cokernels and exact sequences of fppf sheaves of abelian groups
- [Quotient sheaf of a pre-relation](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/quotient-sheaf-of-a-pre-relation.md),
  for the fppf orbit sheaves $G/H$ in 1 and $X/G$ in 3

## Proof depends on

- [Quotients of schemes by finite locally free equivalence relations](../../schemes-and-morphisms/quotients-by-finite-locally-free-relations/exists-quotient-of-finite-locally-free-e.md),
  for the finite locally free surjection with kernel pair $H \times_S G \rightrightarrows G$ in 1
- [A scheme representing a quotient sheaf](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/representing-a-quotient-sheaf.md),
  for the fppf representability criterion in 1
- [Fibre rank of a composite of finite flat morphisms](../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finrank-comp-of-finrank-eq-const.md),
  for rank multiplication in 1 where $G \to G/H$ has constant fibre rank
- [Closed immersions are the proper monomorphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/closed-immersion-iff-proper-and-mono.md),
  for the closed immersion criterion for $G/K \to G''$ in 1
- [Closed immersions preserving the rank over the base are isomorphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/is-iso-of-is-closed-immersion-of-finrank.md),
  for the equal-rank isomorphism criterion in 1
- [Spectra of commutative Hopf algebras](../../schemes-and-morphisms/group-schemes-and-hopf-algebras/affine-group-schemes-and-hopf-algebras/spec-of-commutative-hopf-algebras.md),
  for the group scheme structure on a Hopf spectrum in 2
- [Cartier dual of a Hopf spectrum](../../group-schemes/finite-locally-free/cartier-dual-hopf-spec-iso.md),
  for the affine candidate $\operatorname{Spec}(A^\vee)$ for $G^D$ in 2 (Oort, I.2), where $A$ is the
  coordinate Hopf algebra of $G$ over an affine open $\operatorname{Spec} R$ and
  $A^\vee = \operatorname{Hom}_R(A,R)$
- [The coordinate Hopf algebra of a Cartier dual](../../group-schemes/finite-locally-free/coordinate-hopf-algebra-cartier-dual-nat.md),
  for the natural identification of the affine dual's coordinate Hopf algebra with $A^\vee$
- [Cartier duality is involutive](../../group-schemes/finite-locally-free/cartier-dual-dual-nat-iso.md),
  for the natural double-dual isomorphism over an affine base

## Expansion

- Agreement of the fppf orbit sheaf $G/H$ with the cokernel of $H \hookrightarrow G$ in
  sheaves of abelian groups.
- The $H$-torsor structure of $G \to G/H$ (Stacks Project, Tag 07S7,
  which applies to the action of $H$ on the affine $S$-scheme $G$).
- Finite local freeness of $G/H$ over $S$.
- The fibre rank of $G \to G/H$ as the pullback of the rank of $H$ over $S$.
- Representation of the character sheaf by $\operatorname{Spec}(A^\vee)$ over $\operatorname{Spec} R$.
- Gluing of the local character-sheaf identifications over $S$.
- Identification of affine biduality with the canonical evaluation map to the double character
  sheaf (Oort, I.2).
- Exactness of Cartier duality for fppf short exact sequences (Tate, §§1.2–1.3).
- Descent of line bundles along the $G$-torsor $X \to Y$ in 3 (van der Geer–Moonen, (7.2)–(7.4)).
- Classification of $G_T$-linearisations of $\mathcal{O}_{X_T}$ by characters of $G_T$ under
  the universal pushforward hypothesis in 3.

## Sources

- J. Tate, "p-divisible groups", in *Proceedings of a Conference on Local Fields* (Driebergen,
  1966), Springer, 1967, 158–183: §§1.2–1.3 (finite locally free commutative group schemes, their
  orders in exact sequences and Cartier duality), §2.1 (the exact sequences of a $p$-divisible
  group) and §2.3 (its dual).
- F. Oort, *Commutative Group Schemes*, Lecture Notes in Mathematics 15, Springer, 1966: I.2
  (Cartier duality), as cited by Chai and Oort, (1.20).
- C.-L. Chai and F. Oort, "Moduli of abelian varieties and p-divisible groups: density of Hecke
  orbits, and a conjecture of Grothendieck", lecture notes, arXiv:math/0701479 (version 1): (1.18)
  (the remark on the surjections and exact sequences of the finite stages) and (1.20) (the Serre
  dual through Cartier duality).
