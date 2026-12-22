# Variances of the occupancy times

Let `U` be the transient matrix of a life cycle with
finitely many living stages `S`: entries nonnegative with column sums at most `1` (the death
probabilities `1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path
`l` from stage `j` by `pathWeight U j l`. Then the variance of the number of time steps that an
individual starting in stage `j` spends in stage `i` is the entry `V i j` of
`V = (2 N_dg - I) N - N ⊙ N`.

## Sources

- S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting effects of unobserved heterogeneity and individual stochasticity in the life history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1, "Longevity and stage occupancy", Eq. (5), doi:10.1111/1365-2656.12752, crediting H. Caswell (2001, 2006, 2009).
