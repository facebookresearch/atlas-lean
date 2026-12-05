# Homotopy orbits and fixed points of coherent group spaces

For a coherent $G$-space $X:BG\to\mathcal S$, define $X_{hG}=\operatorname{colim}_{BG}X$
and $X^{hG}=\lim_{BG}X$. Maps $X_{hG}\to Y$ are naturally the maps of diagrams
$X\to\mathrm{const}(Y)$, and maps $Y\to X^{hG}$ are naturally the maps of diagrams
$\mathrm{const}(Y)\to X$. In the simplicial group-action presentation with
underlying weak equivalences, these are the derived orbit and fixed-point objects.
Under comparison with continuous circle actions, the derived orbits are the
Borel homotopy quotient.

## Proof sketch

The two universal properties are the adjunctions to the constant diagram functor.
A simplicial group presents its one-object simplicial category of actions; the
projective model for its simplicial diagrams presents the coherent functor category.
The free bar resolution $EG\to *$ is an underlying equivalence, with $EG$
projectively cofibrant. Thus the derived space of maps from the terminal action
to $X$ is $\operatorname{Map}_G(EG,RX)$ with a fibrant target $RX$. The two-sided
bar $B(*,G,X)$ has $q$th term $G^q\times X$: the faces use the group multiplication
and the action, and the degeneracies use the unit. Its realization computes the
homotopy colimit, equivalently the derived balanced product $EG\times_G X$.

For a continuous circle action, singular complexes carry these bar levels to
the corresponding levels for the singular circle group. The unit inclusion
in $T$ is a cofibration with a neighborhood deformation retract, so the bar's
degeneracies, which insert that unit, give a proper simplicial space. Ordinary
realization of this topological bar computes its derived realization, as does
realization of the corresponding bisimplicial set. Restriction
along $B\mathbb Z\to\operatorname{Sing}(T)$ transports the diagram along an
equivalence on delooping and therefore preserves both its limit and colimit.
This computes the Borel object for the actual circle action, not for the
discretized circle. The fixed-point formula is derived, not the strict fixed
points of an underlying fibrant replacement.

## Depends on

- [Coherent infinity-group actions on spaces](coherent-group-action-on-space.md)
- [Limit in an infinity-category](../../../infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Colimit in an infinity-category](../../../infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [The circle infinity-group and its delooping](circle-infinity-group-model.md)
- [Singular complex and geometric realization](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/singular-realization-adjunction.md)

## Expansion

Compare the free bar resolution and its balanced product and equivariant mapping
space with the coherent colimit and limit. For the circle comparison, identify
the bar diagrams before realization.

## Sources

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), §2.3 and Corollary 2.19 proof, p. 43.
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), [DOI](https://doi.org/10.1016/j.aim.2017.01.008), [author edition](https://arxiv.org/pdf/1511.03589v3), Definition 2.13 and Theorem 2.14 proof.
- Jacob Lurie, *Higher Topos Theory*, Princeton University Press (2009), [corrected edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 4.2.4.4 for the simplicial diagram presentation.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409, [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Appendix C, Definition C.4 and Proposition C.5, for topological homotopy colimits.
