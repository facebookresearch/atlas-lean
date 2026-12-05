# Labelled one-bordisms identify the universal trace as the degree-one circle

For a small space $X$, presented by a CW space, the dimension-one comparison
$\mathrm{Fr}^{\mathrm{rig}}(X)\simeq\operatorname{Bord}^{X}_1$ is symmetric
monoidal. The empty bordism represents the unit, and the generator at a point
of $X$ is positively oriented. For $X=B\mathbb Z$, the positive generator interval
with both ends at the basepoint closes under the duality trace to one positive
circle with a label of degree one, represented by the identity. For each number
of circles the comparison with rotations respects the whole labelled moduli
diagram, including its permutation action and the empty case.

## Proof sketch

Apply the tangential theorem in dimension one to the trivial metric line bundle
on $X$. Its frame bundle is $X\times O(1)$, so equivariant maps from it to the
core of a rigid target are precisely maps from $X$ to that core, by restriction to
the positive frame. This is the same functor of the target as the free rigid
adjunction. Restriction to the positive labelled points identifies the units of
these universal properties, giving the symmetric monoidal comparison. The dual
of a positive point has the opposite orientation. Evaluation and coevaluation
are the interval with the two boundary points on the same side of the bordism.
Gluing along those two points performs the trace and identifies the ends of the
generator interval. Its label represents the positive generator of $\pi_1(X)$
when $X=B\mathbb Z$, hence represents the same mapping-space component as the
identity of $S^1$.

On the fixed domain $M=\coprod_{i=1}^r S^1$, the group of oriented
diffeomorphisms consists of a permutation and a diffeomorphism on each circle.
The inclusion $\Sigma_r\ltimes T^r\to\Sigma_r\ltimes\operatorname{Diff}^+(T)^r$
is a group map and an underlying homotopy equivalence by the smooth deformation
on each factor, which commutes with permutations. The action on
$\operatorname{Map}(M,X)$ is by reparametrization; restricting along this inclusion
gives exactly rotations and permutations. The group map gives an equivalence on
classifying spaces; thus the corresponding derived orbit diagrams have equivalent
colimits, including $r=0$ where the group is trivial and the label space is a point.
The smooth deformation is only a homotopy of spaces and is not used as a group map.

## Depends on

- [The free rigid symmetric monoidal infinity-category](../free-rigid.md)
- [The rigid walking automorphism and its universal trace](../walking-automorphism.md)
- [Homotopy orbits and fixed points of coherent group spaces](space-orbits-fixed-points-and-model-comparison.md)

## Proof depends on

- [Integer-quotient lifts model degree-one circle maps equivariantly](degree-one-mapping-lifts-and-source-model.md)
- [General tangential cobordism classification](../../../cobordism-hypothesis/cobordism-hypothesis-general-tangential.md)

## Expansion

Separate the symmetric monoidal labelled equivalence (with its positive generator),
gluing the generator interval by evaluation and coevaluation, and transporting
the labelled action through the rotation subgroup. Only the trivial line bundle
in dimension one is used here.

## Sources

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), Theorem 2.18 proof, pp. 41–43, including the interval-gluing calculation.
- Jacob Lurie, *On the Classification of Topological Field Theories*, Current Developments in Mathematics 2008, 129–280, [DOI](https://doi.org/10.4310/CDM.2008.v2008.n1.a3), [author edition](https://www.math.ias.edu/~lurie/papers/cobordism.pdf), Definition Sketch 2.4.17, Theorem 2.4.18 and Remark 2.4.19, with the trivial metric line bundle.
