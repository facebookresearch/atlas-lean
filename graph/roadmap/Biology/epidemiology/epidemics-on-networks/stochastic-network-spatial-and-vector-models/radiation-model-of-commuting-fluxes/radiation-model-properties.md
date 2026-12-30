# Radiation model of commuting fluxes

In a finite system of positive populations,
with nonnegative commuter counts and arbitrary real distances, the radiation weight is a difference of
two fractions. A complete enumeration of destinations in strictly increasing distance order
has intervening populations given by prefix sums, starting at zero and increasing by the
preceding destination's population. In that case every prefix flux sum telescopes, and total
outflow is
`T_i * (1 - m_i / (m_i + ∑ j ≠ i, m_j)) = T_i * (1 - m_i / M)`, where `M` includes
the origin. The absolute shortfall is `T_i * m_i / M`; strict shortfall and the relative
shortfall `m_i / M` require `T_i > 0`. Preserving the distance order, including ties,
preserves intervening populations and fluxes when populations and commuter counts are fixed.
Distances are represented by any real array (neither nonnegativity nor metric axioms are needed). Closed balls
are used, with the destination excluded.

Tizzoni et al. (2014) and Simini et al. (2012) assume nonnegative distances; the general statement for arbitrary real distances is derived here.

## Sources

- M. Tizzoni, P. Bajardi, A. Decuyper, et al., "On the use of human mobility proxies for modeling epidemics", PLoS Computational Biology 10(7) (2014) e1003716, Materials and Methods, radiation model Eq. (1), doi:10.1371/journal.pcbi.1003716; F. Simini, M. C. González, A. Maritan, A.-L. Barabási, "A universal model for mobility and migration patterns", Nature 484 (2012) 96–100, doi:10.1038/nature10856.
