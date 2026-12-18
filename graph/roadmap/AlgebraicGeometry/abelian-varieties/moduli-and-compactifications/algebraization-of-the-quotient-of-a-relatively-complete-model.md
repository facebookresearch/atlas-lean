# Algebraization of the quotient of a relatively complete model

Let $\tilde P$ be a [relatively complete model](relatively-complete-model-of-a-split-torus.md) of a split torus $\tilde G$ over $S$ with respect to a [set of periods](periods-and-polarizations-of-a-split-torus.md) $Y$ and a [polarization](periods-and-polarizations-of-a-split-torus.md) $\phi$, where $A$, $I$ and $S$ are as in the definition of a relatively complete model, and for $n \ge 1$ let $P_n$ be a scheme projective over $A/I^n$ with an ample [invertible sheaf](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md) $\mathcal O(1)$ and an [étale](../../schemes-and-morphisms/etale-morphism-of-schemes.md) surjective morphism $\pi_n \colon \tilde P \times_A A/I^n \to P_n$ such that $\pi_n(x) = \pi_n(x')$ exactly when $x$ and $x'$ lie in the same $Y$-[orbit](../../../GroupTheory/permutation-groups/group-actions/orbit.md) and $\pi_n^* \mathcal O(1)$ is the restriction of $\tilde L$ to $\tilde P \times_A A/I^n$, where $\tilde L$ is the invertible sheaf of $\tilde P$. Then there is a scheme $P$ proper over $A$, unique up to unique isomorphism, with an invertible sheaf $\mathcal O(1)$ relatively ample over $A$, such that $P \times_A A/I^n \cong P_n$ compatibly in $n$ and with the sheaves $\mathcal O(1)$. Let $\tilde B = \tilde P \setminus \bigcup_{y \in Y} S_y(\tilde G)$ with its reduced structure. There is a reduced closed subscheme $B \subset P$ with $B \times_A A/I^n = (\tilde B \times_A A/I^n)/Y$ inside $P_n$ for all $n$, and the $I$-adic completion of $G = P \setminus B$ is canonically isomorphic to that of $\tilde G$.

## Depends on

- [Relatively complete model of a split torus](relatively-complete-model-of-a-split-torus.md)
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Periods and polarizations of a split torus](periods-and-polarizations-of-a-split-torus.md)
- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)

## Proof depends on

- [Grothendieck's existence theorem](../deformations-and-p-divisible-groups/grothendieck-existence-theorem.md)
- [Quotients of a relatively complete model modulo powers of the ideal](quotients-of-a-relatively-complete-model-modulo-powers-of-the-ideal.md)

## Expansion

- Prove that the schemes $P_n$ with their sheaves $\mathcal O(1)$ form a formal scheme proper over $A$ with an ample invertible sheaf, whose closed formal subscheme given by the $(\tilde B \times_A A/I^n)/Y$ has as open complement the $I$-adic completion of $\tilde G$ (stated without proof in Mumford, 1972, the construction after Theorem 3.10, p. 253).

## Sources

- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings", *Compositio Math.* 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>: the construction after Theorem 3.10.
