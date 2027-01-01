# Infection field for the residence-times SIS model

Given real vectors of resident
populations $N$, destination risks $β$, removal rates $δ$ and infected counts $I$ on a finite
set of patches and a real residence matrix $P$, put $C=P\,\mathrm{diag}(β/(P^T N))P^T$ with
componentwise division and zero quotients at zero denominators. The rate of change in group
$i$ is $(N_i-I_i)(CI)_i-δ_i I_i$.

## Sources

- D. Bichara et al., arXiv:1503.08881 (2015), Section 2 (not read; unverified).
