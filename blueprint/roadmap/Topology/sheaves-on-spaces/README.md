# Sheaves on topological spaces

## Mathematical overview

A presheaf assigns sections to open sets and restriction maps to inclusions; a sheaf also says how
to recover a section from compatible local sections. The route below starts with sheaves of sets,
then uses sheaves of abelian groups for cohomology. The article lists in [Contents](#contents) are
specialized: the first develops flasque sheaves, Godement constructions and acyclicity; the second
treats compact-support input, additivity and boundedness under a finite-amplitude hypothesis for
the proper direct image of ind-sheaves. Neither list is a prerequisite for the basic constructions.

The main reference for the first four steps is Saunders Mac Lane and Ieke Moerdijk, *Sheaves in
Geometry and Logic*, [Chapter II, “Sheaves of Sets”](https://link.springer.com/chapter/10.1007/978-1-4612-0927-0_4).
The Stacks Project sections give parallel accounts with precise definitions and criteria.

## Reading order

### 1. Restriction and gluing

Order the open subsets of $X$ by inclusion. A presheaf is contravariant: $V\subseteq U$ gives a
restriction $F(U)\to F(V)$. For a sheaf of sets, whenever $U=\bigcup_i U_i$, sections on the $U_i$
that agree on every $U_i\cap U_j$ must come from a unique section on $U$. Try continuous
real-valued functions: agreement makes the pasted function well-defined, and continuity is local.
For general coefficient categories, use the limit of the diagram of sections on the cover
and its pairwise overlaps rather than an elementwise test. Read Mac Lane–Moerdijk II §1 (“Sheaves”) and
[Stacks §6.7, “Sheaves”](https://stacks.math.columbia.edu/tag/006S).

### 2. Stalks and sheafification

At $x\in X$, form the stalk $F_x$ as the colimit over open neighborhoods of $x$, with maps given
by restriction to smaller neighborhoods. Two sections represent the same germ if they agree on
some neighborhood of $x$ in their common domain; the germ of a continuous function contains more
information than its value at $x$. For a presheaf of sets, sections of its sheafification are
families of germs that are *locally represented* by sections of the presheaf. An arbitrary family
of germs need not come from a section. Read Mac Lane–Moerdijk II §§5–6 (“Sheaves and Cross-Sections”
and “Sheaves as Étale Spaces”), [Stacks §6.11, “Stalks”](https://stacks.math.columbia.edu/tag/0078),
and [§6.17, “Sheafification”](https://stacks.math.columbia.edu/tag/007X).

### 3. Maps on a fixed space

A morphism $F\to G$ is a family $F(U)\to G(U)$ commuting with all restrictions, hence induces maps
$F_x\to G_x$. For sheaves of sets, isomorphisms can be checked on stalks. Surjectivity on stalks
means sections of the target lift *locally*, not that every map on sections is surjective. For
morphisms and algebraic coefficients, read Mac Lane–Moerdijk II §§1 and 7. For the stalkwise
isomorphism and local lifting criteria, see [Stacks §6.16, “Exactness and points”](https://stacks.math.columbia.edu/tag/007S). For sheaves
of abelian groups, exactness can likewise be checked on stalks; this is the constant-$\mathbb Z$
case of [Stacks Lemma 17.3.1](https://stacks.math.columbia.edu/tag/01AG). The
[sheaf of morphisms between two sheaves](../../CategoryTheory/sites-and-sheaves/sheaf-of-morphisms-of-sheaves.md)
is a different construction: its spatial sections over $U$ are morphisms between the two sheaves
restricted to $U$.

### 4. Direct and inverse image along a continuous map

For $f\colon X\to Y$, the direct image goes from $X$ to $Y$: $(f_*F)(V)=F(f^{-1}V)$ for open
$V\subseteq Y$. Preimages preserve open covers and overlaps, so a sheaf stays a sheaf. The inverse
image goes from $Y$ to $X$. For a sheaf of sets $G$ on $Y$, first form the **inverse-image presheaf**
on $X$: over an open $U\subseteq X$ take the colimit of $G(V)$ over open neighborhoods $V$ of
$f(U)$, with restriction to smaller $V$.

This presheaf need not be a sheaf. For a two-point discrete space mapping to a point, take $G$
with at least two sections over the point. The inverse-image presheaf assigns the same set to
every nonempty open with identity restrictions, so two different values on the singleton opens
cannot glue. Sheafify to obtain the **inverse-image sheaf** $f^{-1}G$. Its stalk at $x$ is
canonically $G_{f(x)}$, and $f^{-1}$ is left adjoint to $f_*$ on sheaves of sets.

Read Mac Lane–Moerdijk II §9 (“Inverse Image Sheaf”) for the étale-space construction and
[Stacks §6.21, “Continuous maps and sheaves”](https://stacks.math.columbia.edu/tag/008C) for the
presheaf formula and sheaf adjunction. These are constructions for a continuous map of spaces;
they are not a rule that an arbitrary functor between sites induces the same adjunction.

### 5. Global sections and cohomology

For an abelian sheaf $F$, the global sections functor $\Gamma(X,F)=F(X)$ is left exact but need not
preserve surjections of sheaves. Its right derived functors are $H^n(X,F)$. In a short exact
sequence of sheaves, the connecting map sends a global section of the quotient to a class in
$H^1$ of the kernel; the section lifts globally precisely when that class vanishes. Start with
[Stacks §20.2, “Cohomology of sheaves”](https://stacks.math.columbia.edu/tag/01DZ), or Birger
Iversen, *Cohomology of Sheaves*,
[Chapter II, “Sheaf Theory,” pp. 74–145](https://link.springer.com/chapter/10.1007/978-3-642-82783-9_2).

Then read [“An injective sheaf is flasque”](flasque-sheaves/injective-is-flasque.md) and
[“Flasque sheaves are acyclic”](flasque-sheaves/subsingleton-sheaf-h-succ-of-is-flasque.md): a
flasque sheaf has surjective restriction maps and, for abelian coefficients, no positive-degree
sheaf cohomology. The [Godement sheaf](flasque-sheaves/godement-sheaf.md) illustrates the
distinction from step 2: it allows *all* families of stalk elements, not just the locally
represented ones. See [Stacks §20.12](https://stacks.math.columbia.edu/tag/09SV) and
[§20.30](https://stacks.math.columbia.edu/tag/0FKR) for flasque sheaves and the Godement resolution.

For a cover-based route, the
[Čech complex of a presheaf](../../CategoryTheory/sites-and-sheaves/cech-complex-of-a-presheaf.md)
uses products of sections over intersections of opens. Do not identify the cohomology of an
arbitrary fixed cover with sheaf cohomology: read
[Stacks Lemma 20.11.6](https://stacks.math.columbia.edu/tag/01ET) for
the comparison and its acyclicity conditions.

## Beyond the introductory route

To pass from spaces to general sites, read Mac Lane–Moerdijk II §2 (“Sieves and Sheaves”), then
[Chapter III, “Grothendieck Topologies and Sheaves”](https://link.springer.com/chapter/10.1007/978-1-4612-0927-0_5),
§§1–5. On the site of opens, a sieve covers an open when the union of its members is that open.
On a general site, the topology specifies which sieves cover; neither a space of underlying
points nor the spatial stalk test is part of the definition. See
[Sites and Sheaves](../../CategoryTheory/sites-and-sheaves/README.md) and its
[reading guide](../../CategoryTheory/sites-and-sheaves/curriculum/README.md#reading-order), whose
sheaf-condition step includes the topological case. Continue to
[Topos Theory](../../CategoryTheory/topos-theory/README.md) for categories of sheaves, or to
[Locales](../categorical-topology/README.md#locales) for a different viewpoint on opens.

Skyscraper sheaves and extension by zero are further spatial constructions; see
[Stacks §6.27](https://stacks.math.columbia.edu/tag/0099) and
[§6.31](https://stacks.math.columbia.edu/tag/009Z). Sheaves of modules belong to
[Algebra](../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/README.md). The
cohomology step above concerns ordinary sheaf cohomology; compactly supported cohomology,
Borel–Moore homology and Verdier duality are further topics, not prerequisites. Proper direct
image for ind-sheaves is also separate from the ordinary $f_*$ of step 4; the entries below are
not a general introduction to ind-sheaves or enhanced ind-sheaves.

## Contents

- [Flasque sheaves](flasque-sheaves/README.md)
- [Proper direct images of ind-sheaves](proper-direct-images-of-ind-sheaves/README.md)
