# Recognizing decomposition groups over the open curve

Let $U/k$ be a smooth geometrically connected affine hyperbolic curve over a finite field. Let
$\Pi_U^t$ be its arithmetic tame fundamental group, $p_U:\Pi_U^t\to G_k$ its projection to
the absolute Galois group and $\widetilde U$ the inverse image of $U$ in the normalization of
its compactification in the tame extension. Write $D_z$ for the stabilizer of a closed point
$z$ of $\widetilde U$.

Let $Z\subseteq\Pi_U^t$ be closed, with $p_U$ mapping $Z$ isomorphically onto an open subgroup
of $G_k$. Put $k_Z=\bar k^{p_U(Z)}$ and let $U_Z$ be the cover corresponding to $Z$, the
inverse limit of the finite covers for open subgroups containing $Z$. Then $Z=D_z$ for some
$z$ above $U$ if and only if $U_Z$ has a $k_Z$-point whose image in $U$ has residue field
**equal to** $k_Z$ via that point.

For any other such curve $V$ over a finite field, every Frobenius-preserving isomorphism
$\Pi_U^t\xrightarrow{\sim}\Pi_V^t$ carries the set of these decomposition groups onto the
corresponding set for $V$.

## Depends on

- [Tame fundamental groups, point subgroups and Frobenius](tame-point-subgroups.md)
- [Finite étale covers and continuous actions](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md)

## Proof depends on

- [Point counts on finite tame covers](tame-cover-point-counts.md)

## Expansion

Separate the test for containment in a point stabilizer from the test for equality. Recover the
number of points of the limiting cover by normalizing finite-level counts by the number of
fixed cosets. Use inclusion-exclusion over intermediate constant fields to isolate points of
exact field of definition.

## Sources

- Mohamed Saïdi and Akio Tamagawa, [*A Prime-to-$p$ Version of Grothendieck’s Anabelian Conjecture for Hyperbolic Curves over Finite Fields of Characteristic $p>0$*](https://ems.press/journals/prims/articles/2128),
  Publ. RIMS 45 (2009), §1 with all primes, Definitions 1.16, 1.19–1.20, Proposition 1.21(ii),
  Corollary 1.22(i), Proposition 1.23(i)–(ii) and Theorem 1.24, pp. 152–157.
