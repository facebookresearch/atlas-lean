# Labelled Partitioning duality

Alberti's labelled partitioning duality (Theorem 3.8): the general labelled
partitioning process is dual to the psi-recombination flow through the product of
labelled block marginals. Starting from the one-block partition with the empty label
recovers the population distribution. The head label has the transition law of `Y`
and is unchanged by every recombination event.

`encode` realizes finite signed measures as a Banach space with exactly the
norm of total variation. Assumption 2(d) is represented by `hSmooth` and
`hDomain`; the latter uses the strong generator domain on bounded continuous
vector observables. `hJoint` makes explicit the continuity used in the source
proof of Theorem 3.8. `hIntegrable` spells out the Bochner integrability implicit
in the source's duality convention. The product measurable space is assumed
Borel, so block products are distributions on the stated type space.

## Sources

- Frederic Alberti, "Labeled partitions in action: Recombination, selection, mutation and more", Stochastics and Dynamics 24 (2024), 2450014, https://doi.org/10.1142/s021949372450014x; arXiv:2203.10874v2, https://arxiv.org/abs/2203.10874v2, Assumptions 1 and 2, Definition 3.6, Theorem 3.8, Remark 3.5 and Appendix A.
