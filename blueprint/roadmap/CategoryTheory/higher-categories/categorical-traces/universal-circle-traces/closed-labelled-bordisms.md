# Endomorphisms of the empty labelled oriented one-bordism

For a small space $X$, the endomorphism space of the empty object in the
oriented one-bordism category over $X$ is
$$
\coprod_{r\geq0}\operatorname{Map}\bigl(\coprod_{i=1}^r S^1,X\bigr)
_{h(\Sigma_r\ltimes(S^1)^r)} .
$$
The group permutes the circles and rotates their parametrizations; the $r=0$
term is a point. The empty object is the tensor unit, so this also gives the
endomorphism space of the unit of $\mathrm{Fr}^{\mathrm{rig}}(X)$ under
the symmetric monoidal labelled bordism equivalence.

## Proof sketch

A bordism from the empty object to itself is a compact closed oriented
one-manifold with a label in $X$. Forget the label. The resulting moduli space
splits by the number of circles $r$, with $r$th summand the classifying space
of their oriented diffeomorphism group. Its homotopy fiber over the fixed
union of circles is the mapping space from that union to $X$, and the
transport on the fiber is reparametrization. Hence the total space of the
fibration over that summand is the homotopy quotient of the label space.
Restrict the action along the rotation group comparison. The symmetric
monoidal labelled equivalence identifies the two units.

## Depends on

- [The free rigid symmetric monoidal infinity-category](free-rigid.md)
- [Homotopy orbits and fixed points of coherent group spaces](coherent-actions-and-source-models/space-orbits-fixed-points-and-model-comparison.md)

## Proof depends on

- [Labelled one-bordisms identify the universal trace as the degree-one circle](coherent-actions-and-source-models/labelled-one-bordism-trace-and-group-comparison.md)

## Expansion

Separate the fibration forgetting labels, its mapping-space fiber and action,
and the identification of the total space with the homotopy quotient in each
summand. Include the empty summand and the identification with the free rigid
category's tensor unit.

## Sources

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), Theorem 2.18 proof, pp. 41–42.
- Jacob Lurie, *On the Classification of Topological Field Theories*, Current Developments in Mathematics 2008, 129–280, [DOI](https://doi.org/10.4310/CDM.2008.v2008.n1.a3), [author edition](https://www.math.ias.edu/~lurie/papers/cobordism.pdf), Theorem 2.4.18 and Remark 2.4.19, in dimension one.
