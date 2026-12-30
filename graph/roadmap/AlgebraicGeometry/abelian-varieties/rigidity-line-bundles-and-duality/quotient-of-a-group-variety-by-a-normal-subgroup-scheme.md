# Quotient of a group variety by a closed normal subgroup scheme

Let $k$ be a field. A group variety over $k$ is a smooth group scheme of finite type over $k$.
Let $G$ be a group variety over $k$ and $N \subseteq G$ a closed subgroup scheme, not necessarily
smooth. Assume that $N$ is normal: for every $k$-algebra $R$, the subgroup $N(R)$ is normal in
$G(R)$.

There exist a group variety $Q$ over $k$ and a faithfully flat (flat and surjective) homomorphism
$q \colon G \to Q$ over $k$ with scheme-theoretic kernel $N$, that is, the fibre of $q$ over the
identity of $Q$ is $N$.

For every such pair $(Q,q)$, let $H$ be any group scheme of finite type over $k$. Given a
homomorphism $f \colon G \to H$ over $k$ with $N \subseteq \ker f$, there is a unique
homomorphism $u \colon Q \to H$ over $k$ satisfying $u \circ q = f$.

For any two such pairs $(Q,q)$ and $(Q',q')$ there is a unique isomorphism of group varieties
$v \colon Q \to Q'$ over $k$ satisfying $v \circ q = q'$.

## Depends on

- [Group schemes over a base](../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md),
  for the group structures, points and homomorphisms
- [Finite type over a field](../flatness-and-etaleness-criteria-steps/is-finite-type-over-field.md)
- [Smooth group schemes](../flatness-and-etaleness-criteria-steps/is-smooth.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)

## Proof depends on

- [Quotient sheaf of a pre-relation](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/quotient-sheaf-of-a-pre-relation.md),
  for the coequalizer in fppf sheaves of the maps induced by $(g,n) \mapsto gn$ and
  $(g,n) \mapsto g$ on $G \times_k N$
- [A scheme representing a quotient sheaf](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/representing-a-quotient-sheaf.md),
  for identifying the target of a given $q$ with the quotient by right translation
- [Smooth schemes over a field are reduced](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-reduced-of-smooth-over-field.md),
  for $G$ after extension of the base field

## Expansion

A further expansion should separate the construction of the coset space as a scheme with faithfully
flat projection (Milne, Theorems 5.28 and B.37) from the extension of the group law in the normal
case (Proposition 5.12). It should also link the identification of $G \times_k N$ with
$G \times_Q G$ (Proposition 5.24) and the descent of smoothness of the group along a faithfully
flat homomorphism (Proposition 1.62(b)).

## Sources

- J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, corrected reprint (2022), <https://www.jmilne.org/math/Books/iAG2022.pdf>:
  Definitions 1.1–1.3, Proposition 1.26(b) and Definition 1.51(a) (group varieties and normality);
  §1e, pp. 23–24 (kernel and Proposition 1.62(b) on smoothness); Definition 5.5, p. 99;
  Theorem 5.13 and the following paragraph, p. 101 (factorization and uniqueness); Theorem 5.14,
  p. 102, with its general case on pp. 104–105 (existence). See also Proposition 5.12, p. 101,
  Propositions 5.24–5.25 and Theorem 5.28, pp. 104–105, and Theorem B.37 and Remark B.38,
  pp. 609–610.
