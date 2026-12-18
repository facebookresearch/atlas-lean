# Quotients of a relatively complete model modulo powers of the ideal

Let $\tilde P$, with its [invertible sheaf](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md) $\tilde L$, be a [relatively complete model](relatively-complete-model-of-a-split-torus.md) of a split torus $\tilde G$ over $S$ with respect to a [set of periods](periods-and-polarizations-of-a-split-torus.md) $Y$ and a [polarization](periods-and-polarizations-of-a-split-torus.md) $\phi$, where $A$, $I$ and $S$ are as in the definition of a relatively complete model. Then for every $n \ge 1$ there are a scheme $P_n$ projective over $A/I^n$, an ample invertible sheaf $\mathcal O(1)$ on $P_n$ and an [étale](../../schemes-and-morphisms/etale-morphism-of-schemes.md) surjective morphism $\pi \colon \tilde P \times_A A/I^n \to P_n$ such that, set-theoretically, $\pi(x) = \pi(x')$ exactly when $x$ and $x'$ lie in the same $Y$-[orbit](../../../GroupTheory/permutation-groups/group-actions/orbit.md), and such that the restriction of $\tilde L$ to $\tilde P \times_A A/I^n$ is the pull-back of $\mathcal O(1)$.

## Depends on

- [Relatively complete model of a split torus](relatively-complete-model-of-a-split-torus.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Periods and polarizations of a split torus](periods-and-polarizations-of-a-split-torus.md)
- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)

## Proof depends on

- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Expansion

- Prove that a morphism locally of finite type from an irreducible scheme that satisfies the valuative criterion for properness for all valuations is proper (Mumford, 1972, Lemma 3.4).
- Prove that every irreducible component of $\tilde P \times_A A/I$ is proper over $A/I$ (Mumford, 1972, Proposition 3.3).
- Prove that the [closure](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) $\bar U_0$ of $U \times_A A/I$ in $\tilde P \times_A A/I$ is proper over $S_0$, for $U$ as in the definition of a relatively complete model (Mumford, 1972, Corollary 3.5).
- Prove that there is a finite subset $F \subset Y$ such that $S_y(\bar U_0) \cap S_z(\bar U_0) \neq \emptyset$ implies $y - z \in F$ (Mumford, 1972, Proposition 3.6).
- Find a source for the fact that an invertible sheaf on a scheme proper over $A/I^n$ is ample when its pull-back along a finite surjective morphism from a scheme proper over $A/I^n$ is ample.
- Prove that a finite group acting freely on a projective scheme and on an ample invertible sheaf on it has a projective quotient to which the sheaf descends as an ample sheaf (stated without proof in Mumford, 1972, proof of Theorem 3.10).

## Sources

- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings", *Compositio Math.* 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>: Lemma 3.4, Proposition 3.3, Corollary 3.5, Proposition 3.6 and Theorem 3.10.
