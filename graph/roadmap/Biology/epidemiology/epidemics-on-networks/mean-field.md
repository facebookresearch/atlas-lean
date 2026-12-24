# Network SIRS mean-field update

On a locally finite simple graph let $R,I$ be
real vertex functions and $β,δ,γ$ real parameters. In the probability model these parameters
lie in $[0,1]$ and $R,I$ are recovered and infected fractions. At vertex $i$ with neighbour
set $N_i$ the new recovered coordinate is $(1-γ)R_i+δ I_i$. The infected coordinate is
$(1-δ)I_i$ plus
the susceptible fraction $1-R_i-I_i$ times $1-\prod_{j\in N_i}(1-β I_j)$, with empty product one.

## Sources

- [N. Azizan Ruhi and B. Hassibi, *SIRS Epidemics on Complex Networks: Concurrence of Exact Markov Chain and Approximated Models* (arXiv:1503.07576, 2015, §II)](<https://arxiv.org/abs/1503.07576>) (not read; unverified).
