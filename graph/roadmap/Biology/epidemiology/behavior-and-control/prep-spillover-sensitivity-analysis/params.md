# Parameters of the multigroup HIV model with PrEP

For a type `G` of risk groups, a
parameter set `P : Params G` gives the recruitment rate `Π_j = P.recruit j` of each group `j`, the
natural death rate `μ = P.mu`, the disease-induced death rate `δ_j = P.delta j`, the fraction
`ε_j = P.prep j` of susceptibles of group `j` on PrEP (taken fully effective) and the transmission
matrix `B = P.contact`, whose entry `B j m` is the rate at which a susceptible of group `j` meets
and is infected by an infected member of group `m` per unit prevalence of group `m`.
