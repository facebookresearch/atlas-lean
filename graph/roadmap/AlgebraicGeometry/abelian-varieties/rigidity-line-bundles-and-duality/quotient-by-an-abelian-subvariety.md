# Quotient of an abelian variety by an abelian subvariety

Let $k$ be a field and $B$ an [abelian variety](../abelian-schemes/abelian-scheme.md) over $k$. An **abelian subvariety**
of $B$ (defined over $k$) is a closed subgroup scheme $C$ of $B$ that is itself an abelian variety
over $k$. A **quotient of $B$ by $C$** (over $k$) is a pair $(A, \nu)$ of an abelian variety $A$ over
$k$ and a [homomorphism](../homomorphisms-of-abelian-schemes.md) $\nu \colon B \to A$ over $k$ that is
surjective and whose kernel $\nu^{-1}(0_A)$ is $C$.

A quotient $(A, \nu)$ has the universal property of $B / C$: every homomorphism $B \to A'$ of
abelian varieties over $k$ that vanishes on $C$ factors uniquely through $\nu$. In particular two
quotients $(A, \nu)$ and $(A', \nu')$ of $B$ by $C$ are isomorphic by a unique isomorphism
$\varphi \colon A \to A'$ with $\varphi \circ \nu = \nu'$, and $\dim A = \dim B - \dim C$. For every abelian
subvariety $C$ of $B$ defined over $k$ a quotient of $B$ by $C$ over $k$ exists. Shimura's
quotient of $B$ by an abelian subvariety $C$ is such a pair: "a couple $(A, \nu)$ formed by an abelian
variety $A$ which canonically represents $B/C$ and a natural map $\nu \colon B \to A$ with
$C = \mathrm{Ker}(\nu)$ (cf. Chow [3])".

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties

## Proof depends on

- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md), for
  normality of $C$ in $B$ by commutativity
- [Quotient of a group variety by a closed normal subgroup scheme](quotient-of-a-group-variety-by-a-normal-subgroup-scheme.md),
  for existence over $k$, the universal property and uniqueness up to unique isomorphism
- [A group variety that is a quotient of an abelian variety](group-variety-quotient-of-an-abelian-variety.md),
  for the target of the quotient map from $B$ to be an abelian variety
- [Surjective homomorphisms onto reduced group schemes are flat](../flatness-and-etaleness-criteria-steps/surjective-homomorphisms-onto-reduced-groups-are-flat.md),
  for faithful flatness of $\nu$ in every pair $(A,\nu)$ of the definition
- [Dimension of the kernel of a homomorphism of abelian varieties](../gaudron-r-mond-isogeny-estimate/complete-reducibility/dimension-of-the-kernel-of-a-homomorphism.md),
  for the dimension formula with $\ker \nu = C$ and $\nu(B) = A$

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 525 (the definition of
  a quotient of $B$ by an abelian subvariety $C$, "cf. Chow [3]").
- W.-L. Chow, *On the quotient variety of an abelian variety*, Proc. Nat. Acad. Sci. U.S.A. 38
  (1952), 1039–1044, as cited in Shimura (1973) above; not read for this page.
- J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, corrected reprint (2022), <https://www.jmilne.org/math/Books/iAG2022.pdf>:
  Proposition 1.70, p. 28 (faithful flatness), Theorems 5.13–5.14 and the paragraph after
  Theorem 5.13, pp. 101–102 (universal property, uniqueness and existence), and Proposition 5.23,
  p. 104 (dimension).
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Corollary 1.4, p. 9 (commutativity),
  and the proof of Proposition 7.1, p. 32 (dimension of the fibres over the image).
