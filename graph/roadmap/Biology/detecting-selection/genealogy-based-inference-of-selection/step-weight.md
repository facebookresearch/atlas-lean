# Step weights of the hidden Markov model

For lineage data $D$, state frequencies `freq`,
a trajectory chain $c$, an epoch $i$ and states $y$ in epoch $i$ and $z$ in epoch $i + 1$, the
transition weight times the factor of epoch $i$: the derived and ancestral factors at frequency
`freq y` if `freq z > 0`, and the mixed factor otherwise.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text, Section 1.3, Eqs. (2) and (5) (one transition probability and one coalescence factor per epoch).
